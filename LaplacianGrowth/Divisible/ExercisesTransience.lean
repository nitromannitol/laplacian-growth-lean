import LaplacianGrowth.Divisible.DiracPlusOne
import LaplacianGrowth.Divisible.GeneralLAP
import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Divisible.OdometerSup

/-!
# Finitely many excess masses: stabilization if and only if transience

`chapter-divisible-sandpile.tex`, exercise `x.green.stabilize` (line 1691); solution in `chapter-solutions.tex`, lines
4860-4881. If `σ` stabilizes and `β = σ(w) - 1 > 0`, then `1 + β δ_w ≤ σ`, so `u_∞^{1 + β δ_w} ≤ u_∞^σ < ∞` by
`l.monotonicity`, hence `1 + β δ_w` stabilizes and the walk is transient by `p.diracplusone`. Conversely, if the walk is
transient, the Green function is finite, `f(x) = ∑_w (σ(w) - 1) 𝒢(x, w)` is nonnegative and `σ + Δf = 1` because
`Δ_x 𝒢(x, w) = -δ_w(x)`, so `σ` stabilizes by the least action principle.
-/

open MeasureTheory
open scoped ENNReal

universe u

namespace LaplacianGrowth.ExercisesTransience

open Digraph DiracPlusOne

variable {V : Type u} [DecidableEq V] (G : Digraph V)

/-! ### `p.diracplusone` in the forms used by the solution -/

/-- `p.diracplusone`: `u_∞^{1 + β δ_o}(v) = β 𝒢(o, v)` in `[0, ∞]`. -/
theorem divOdometerInf_diracPlusOne [Nontrivial V] (hs : G.IsSimple) (hsym : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (o : V) (β : ℝ) (hβ : 0 ≤ β) (v : V) :
    G.divOdometerInf (diracPlusOne o β) v = ENNReal.ofReal β * G.green o v := by
  have hdeg : ∀ x, 0 < G.deg x := G.one_le_deg_of_isStronglyConnected hc
  rw [← G.procOdometer_parallelProc_eq_divOdometerInf hs hsym hc (diracPlusOne o β) v]
  exact procOdometer_diracPlusOne G hs hsym hdeg o β hβ v

/-- `t.LAP`: if `σ` stabilizes, `u_∞^σ` is finite. -/
theorem divOdometerInf_lt_top_of_divStabilizes [Nontrivial V] (hs : G.IsSimple) (hc : G.IsStronglyConnected)
    (σ : V → ℝ) (hσ : G.DivStabilizes σ) (x : V) : G.divOdometerInf σ x < ⊤ := by
  obtain ⟨f, hf⟩ := (G.divStabilizes_iff_nonempty hs hc σ).1 hσ
  have h : G.divOdometerInf σ x ≤ ENNReal.ofReal (f x) := by
    unfold Digraph.divOdometerInf
    exact iInf₂_le f hf
  exact lt_of_le_of_lt h ENNReal.ofReal_lt_top

/-- `t.LAP` (iii): if `u_∞^σ` is finite at some vertex, `σ` stabilizes. -/
theorem divStabilizes_of_divOdometerInf_lt_top [Nontrivial V] (hs : G.IsSimple) (hc : G.IsStronglyConnected)
    (σ : V → ℝ) (x : V) (h : G.divOdometerInf σ x < ⊤) : G.DivStabilizes σ := by
  rw [G.divStabilizes_iff_nonempty hs hc]
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h1 : G.divOdometerInf σ x = ⊤ := by
    unfold Digraph.divOdometerInf
    simp [hne]
  exact h.ne h1

/-- `p.diracplusone` (b): if `1 + β δ_o` stabilizes, the walk from `o` is transient. -/
theorem not_isRecurrentAt_of_divStabilizes_diracPlusOne [Nontrivial V] (hs : G.IsSimple) (hsym : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (o : V) (β : ℝ) (hβ : 0 < β) (hσ : G.DivStabilizes (diracPlusOne o β)) :
    ¬ G.IsRecurrentAt o := by
  intro hr
  have hdeg : ∀ x, 0 < G.deg x := G.one_le_deg_of_isStronglyConnected hc
  have h := divOdometerInf_lt_top_of_divStabilizes G hs hc _ hσ o
  rw [divOdometerInf_diracPlusOne G hs hsym hc o β hβ.le o, green_eq_top_of_recurrent G hdeg hc o hr o,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 hβ).ne'] at h
  exact lt_irrefl _ h

/-! ### The Green function: finiteness and its Laplacian -/

/-- Solution line 4868: if the walk from `x` is transient, the Green function `𝒢(x, w)` is finite; here as
summability of `n ↦ P_x{X_n = w}`. -/
theorem summable_pj_toReal [Nontrivial V] (hc : G.IsStronglyConnected) (w x : V) (hnr : ¬ G.IsRecurrentAt x) :
    Summable fun n => (pj G n x w).toReal := by
  have hdeg : ∀ x, 0 < G.deg x := G.one_le_deg_of_isStronglyConnected hc
  have hT : ∑' n, pj G n x w ≠ ⊤ := by
    intro h
    have hg := green_lt_top_of_transient G hdeg hc x hnr w
    unfold Digraph.green at hg
    have h' : ∑' n : ℕ, driverLaw {ω | G.walkPath x ω n = w} = ⊤ := h
    rw [h', ENNReal.mul_top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))] at hg
    exact lt_irrefl _ hg
  exact ENNReal.summable_toReal hT

omit [DecidableEq V] in
/-- `𝒢(x, w) = (1/deg w) ∑_n P_x{X_n = w}` as real numbers (`eq:green-normalized`). -/
theorem green_toReal_eq (x w : V) :
    (G.green x w).toReal = (G.deg w : ℝ)⁻¹ * ∑' n, (pj G n x w).toReal := by
  unfold Digraph.green
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.tsum_toReal_eq fun n => measure_ne_top _ _]
  rfl

omit [DecidableEq V] in
/-- The first-step identity `P_x{X_{n+1} = w} = (1/deg x) ∑_{y ∼ x} P_y{X_n = w}` (book lines 580-581), as real
numbers. -/
theorem pj_succ_toReal (hdeg : ∀ x, 0 < G.deg x) (n : ℕ) (x w : V) :
    (pj G (n + 1) x w).toReal = (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), (pj G n (G.head x i) w).toReal := by
  rw [pj_succ G n x w (hdeg x), ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 (by exact_mod_cast (hdeg x).ne')) (pj_ne_top G n _ w), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]


/-- Solution lines 4874-4879; book lines 579-585 (summing the first-step identity): when the Green function is
finite, `Δ_x 𝒢(x, w) = -δ_w(x)`, by summing the first-step identity over `n ≥ 0`: the sum telescopes to
`-P_x{X_0 = w} = -δ_w(x)`, times `deg x / deg w`. -/
theorem laplacian_green [Nontrivial V] (hc : G.IsStronglyConnected) (w : V) (hnr : ∀ x, ¬ G.IsRecurrentAt x)
    (x : V) : G.laplacian (fun y => (G.green y w).toReal) x = -(if x = w then 1 else 0) := by
  have hdeg : ∀ x, 0 < G.deg x := G.one_le_deg_of_isStronglyConnected hc
  have hsum : ∀ y, Summable fun n => (pj G n y w).toReal := fun y => summable_pj_toReal G hc w y (hnr y)
  have hd : (G.deg x : ℝ) ≠ 0 := by exact_mod_cast (hdeg x).ne'
  have hstep : ∀ n, ∑ i : Fin (G.deg x), (pj G n (G.head x i) w).toReal
      = (G.deg x : ℝ) * (pj G (n + 1) x w).toReal := fun n => by
    rw [pj_succ_toReal G hdeg n x w, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  have hswap : ∑ i : Fin (G.deg x), ∑' n, (pj G n (G.head x i) w).toReal
      = ∑' n, ∑ i : Fin (G.deg x), (pj G n (G.head x i) w).toReal :=
    (Summable.tsum_finsetSum (f := fun (i : Fin (G.deg x)) (n : ℕ) => (pj G n (G.head x i) w).toReal)
      fun i _ => hsum (G.head x i)).symm
  have h0 : (pj G 0 x w).toReal = if x = w then 1 else 0 := by
    rw [pj_zero]
    split_ifs <;> simp
  have hlapeq : G.laplacian (fun y => (G.green y w).toReal) x = (G.deg w : ℝ)⁻¹ *
      (∑ i : Fin (G.deg x), ∑' n, (pj G n (G.head x i) w).toReal - (G.deg x : ℝ) * ∑' n, (pj G n x w).toReal) := by
    unfold Digraph.laplacian
    simp only [green_toReal_eq G]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hlapeq, hswap, tsum_congr hstep, tsum_mul_left, (hsum x).tsum_eq_zero_add, h0]
  by_cases hx : x = w
  · subst hx
    rw [if_pos rfl, show ∀ a b : ℝ, a * b - a * (1 + b) = -a from fun a b => by ring, mul_neg,
      inv_mul_cancel₀ hd]
  · rw [if_neg hx]
    ring

/-! ### Transience does not depend on the starting vertex -/

/-- FILL (the reading of "transient" at every `o`; on a connected graph transience does not depend on the starting
vertex): if the expected number of returns to `w` is finite, so is the expected number of returns to `o`: a return
path at `o` of length `n` sits inside a return path at `w` of length `m + n + m'`. -/
theorem tsum_pj_lt_top_of_tsum_pj_lt_top (hdeg : ∀ x, 0 < G.deg x) (hc : G.IsStronglyConnected) (w o : V)
    (h : ∑' n, pj G n w w < ⊤) : ∑' n, pj G n o o < ⊤ := by
  obtain ⟨m, hm⟩ := exists_pj_ne_zero G hdeg hc w o
  obtain ⟨m', hm'⟩ := exists_pj_ne_zero G hdeg hc o w
  have h1 : pj G m w o * pj G m' o w * ∑' n, pj G n o o ≤ ∑' n, pj G n w w := by
    rw [← ENNReal.tsum_mul_left]
    calc ∑' n, pj G m w o * pj G m' o w * pj G n o o ≤ ∑' n, pj G (m + n + m') w w :=
          ENNReal.tsum_le_tsum fun n => by
            calc pj G m w o * pj G m' o w * pj G n o o = pj G m w o * pj G n o o * pj G m' o w := by ring
              _ ≤ pj G (m + n) w o * pj G m' o w := mul_le_mul' (pj_add_ge G hdeg n o o m w) le_rfl
              _ ≤ pj G (m + n + m') w w := pj_add_ge G hdeg m' o w (m + n) w
      _ ≤ ∑' n, pj G n w w :=
          ENNReal.tsum_comp_le_tsum_of_injective (f := fun n => m + n + m')
            (fun a b hab => by
              have hab' : m + a + m' = m + b + m' := hab
              omega) (fun n => pj G n w w)
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (mul_ne_zero hm hm')] at h1
  exact (lt_of_le_of_lt h1 h).ne rfl

/-- FILL (the reading of "transient" at every `o`): on a connected graph, transience from `w` gives transience from
`o`. -/
theorem not_isRecurrentAt_of_not_isRecurrentAt [Nontrivial V] (hc : G.IsStronglyConnected) (w o : V)
    (h : ¬ G.IsRecurrentAt w) : ¬ G.IsRecurrentAt o := by
  intro hr
  have hdeg : ∀ x, 0 < G.deg x := G.one_le_deg_of_isStronglyConnected hc
  have h1 := tsum_pj_lt_top_of_tsum_pj_lt_top G hdeg hc w o (tsum_pj_lt_top_of_ne_one G w h)
  exact h1.ne (tsum_pj_eq_top_of_eq_one G o hr)

/-! ### `x.green.stabilize` -/

omit [DecidableEq V] in
/-- The Laplacian of a finite sum of functions. -/
theorem laplacian_finset_sum {ι : Type*} (S : Finset ι) (F : ι → V → ℝ) (x : V) :
    G.laplacian (fun y => ∑ w ∈ S, F w y) x = ∑ w ∈ S, G.laplacian (F w) x := by
  unfold Digraph.laplacian
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_comm

/-- Solution lines 4861-4866: if `σ ≥ 1` stabilizes and `σ(w) > 1`, then `1 + β δ_w ≤ σ` with `β = σ(w) - 1`, so
`u_∞^{1 + β δ_w} ≤ u_∞^σ < ∞` by `l.monotonicity`, `1 + β δ_w` stabilizes by `t.LAP` (iii), and the walk is transient
by `p.diracplusone` (b). -/
theorem transient_of_divStabilizes [Nontrivial V] (hs : G.IsSimple) (hsym : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (σ : V → ℝ) (h1 : 1 ≤ σ) (hne : (Function.support (σ - 1)).Nonempty) (o : V)
    (hσ : G.DivStabilizes σ) : ¬ G.IsRecurrentAt o := by
  have h1' : ∀ x, (1 : ℝ) ≤ σ x := h1
  obtain ⟨w, hw⟩ := hne
  have hwne : σ w - 1 ≠ 0 := hw
  have hβ : 0 < σ w - 1 := lt_of_le_of_ne (sub_nonneg.2 (h1' w)) (Ne.symm hwne)
  have hle : diracPlusOne w (σ w - 1) ≤ σ := by
    intro x
    show 1 + (if x = w then σ w - 1 else 0) ≤ σ x
    by_cases hx : x = w
    · rw [if_pos hx, hx]
      linarith
    · rw [if_neg hx]
      linarith [h1' x]
  have hlt : G.divOdometerInf (diracPlusOne w (σ w - 1)) w < ⊤ :=
    lt_of_le_of_lt (G.divOdometerInf_mono _ _ hle w) (divOdometerInf_lt_top_of_divStabilizes G hs hc σ hσ w)
  have hstab := divStabilizes_of_divOdometerInf_lt_top G hs hc _ w hlt
  exact not_isRecurrentAt_of_not_isRecurrentAt G hc w o
    (not_isRecurrentAt_of_divStabilizes_diracPlusOne G hs hsym hc w _ hβ hstab)

/-- Solution lines 4868-4880: if the walk is transient, the Green function is finite, so
`f(x) = ∑_{w ∈ supp(σ - 1)} (σ(w) - 1) 𝒢(x, w)` is a finite nonnegative function, and since `Δ_x 𝒢(x, w) = -δ_w(x)`,
`σ + Δf = 1`; so `σ` stabilizes by the least action principle. -/
theorem divStabilizes_of_transient [Nontrivial V] (hs : G.IsSimple) (_hsym : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (σ : V → ℝ) (h1 : 1 ≤ σ) (hfin : (Function.support (σ - 1)).Finite) (o : V)
    (hnr : ¬ G.IsRecurrentAt o) : G.DivStabilizes σ := by
  have h1' : ∀ x, (1 : ℝ) ≤ σ x := h1
  have hw : ∀ w, ¬ G.IsRecurrentAt w := fun w => not_isRecurrentAt_of_not_isRecurrentAt G hc o w hnr
  rw [G.divStabilizes_iff_nonempty hs hc]
  refine ⟨fun x => ∑ w ∈ hfin.toFinset, (σ w - 1) * (G.green x w).toReal, fun x =>
    Finset.sum_nonneg fun w _ => mul_nonneg (sub_nonneg.2 (h1' w)) ENNReal.toReal_nonneg, fun x => ?_⟩
  show σ x + G.laplacian (fun y => ∑ w ∈ hfin.toFinset, (σ w - 1) * (G.green y w).toReal) x ≤ 1
  rw [laplacian_finset_sum G hfin.toFinset (fun w y => (σ w - 1) * (G.green y w).toReal) x]
  have hlapw : ∀ w ∈ hfin.toFinset, G.laplacian (fun y => (σ w - 1) * (G.green y w).toReal) x
      = -(if x = w then σ w - 1 else 0) := by
    intro w _
    rw [laplacian_const_mul G (σ w - 1) (fun y => (G.green y w).toReal) x, laplacian_green G hc w hw x]
    by_cases hx : x = w
    · rw [if_pos hx, if_pos hx]
      ring
    · rw [if_neg hx, if_neg hx]
      ring
  have hsum : ∑ w ∈ hfin.toFinset, (if x = w then σ w - 1 else 0) = σ x - 1 := by
    rw [Finset.sum_ite_eq]
    by_cases hx : x ∈ hfin.toFinset
    · rw [if_pos hx]
    · rw [if_neg hx]
      have hx0 : ¬ (σ x - 1 ≠ 0) := fun h => hx (hfin.mem_toFinset.2 h)
      linarith [not_not.1 hx0]
  have heq : σ x + ∑ w ∈ hfin.toFinset, G.laplacian (fun y => (σ w - 1) * (G.green y w).toReal) x = 1 := by
    rw [Finset.sum_congr rfl hlapw, Finset.sum_neg_distrib, hsum]
    ring
  exact heq.le

/-- Exercise `x.green.stabilize`: for `σ ≥ 1` with `σ - 1` of finite nonempty support, `σ` stabilizes if and only if
the walk is transient. -/
theorem divStabilizes_iff_transient [Nontrivial V] (hs : G.IsSimple) (hsym : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (σ : V → ℝ) (h1 : 1 ≤ σ) (hfin : (Function.support (σ - 1)).Finite)
    (hne : (Function.support (σ - 1)).Nonempty) (o : V) : G.DivStabilizes σ ↔ ¬ G.IsRecurrentAt o :=
  ⟨transient_of_divStabilizes G hs hsym hc σ h1 hne o, divStabilizes_of_transient G hs hsym hc σ h1 hfin o⟩

end LaplacianGrowth.ExercisesTransience
