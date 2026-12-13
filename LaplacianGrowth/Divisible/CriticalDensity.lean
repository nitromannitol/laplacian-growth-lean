import LaplacianGrowth.Divisible.BoundedDegree
import LaplacianGrowth.Divisible.OdometerSup
import LaplacianGrowth.Divisible.LeastAction

/-!
# Conservation of expected mass (`p.cden`)

`chapter-divisible-sandpile.tex`, lines 1341-1427 (pin `65beea4`). Part 1: equivariance of parallel toppling under graph automorphisms,
integrability of `σ^U_k(v)`, and parts (a) and (b).
-/

open MeasureTheory
open scoped ENNReal

universe u

namespace LaplacianGrowth
namespace CriticalDensity

open Digraph BoundedDegree

variable {V : Type u} [DecidableEq V] (G : Digraph V)

/-! ### Automorphisms and the parallel update -/

theorem sum_nbrs_perm (ψ : Equiv.Perm V) (hψ : G.IsAutomorphism ψ) {M : Type*} [AddCommMonoid M] (f : V → M) (x : V) :
    ∑ w ∈ Digraph.Expl.nbrs G x, f (ψ w) = ∑ u ∈ Digraph.Expl.nbrs G (ψ x), f u :=
  Finset.sum_equiv ψ (fun w => by rw [Digraph.Expl.mem_nbrs, Digraph.Expl.mem_nbrs]; exact hψ x w) (fun _ _ => rfl)

theorem deg_perm (hs : G.IsSimple) (ψ : Equiv.Perm V) (hψ : G.IsAutomorphism ψ) (x : V) : G.deg (ψ x) = G.deg x := by
  have := sum_nbrs_perm G ψ hψ (fun _ => (1 : ℕ)) x
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
  rw [← card_nbrs G hs, ← card_nbrs G hs, this]

theorem lap_eq (hs : G.IsSimple) (f : V → ℝ) (x : V) :
    G.laplacian f x = ∑ w ∈ Digraph.Expl.nbrs G x, f w - G.deg x * f x := by
  rw [laplacian_apply_eq, sum_head G hs]

theorem lap_perm (hs : G.IsSimple) (ψ : Equiv.Perm V) (hψ : G.IsAutomorphism ψ) (f : V → ℝ) (x : V) :
    G.laplacian (fun v => f (ψ v)) x = G.laplacian f (ψ x) := by
  rw [lap_eq G hs, lap_eq G hs, sum_nbrs_perm G ψ hψ f x, deg_perm G hs ψ hψ]

/-- Parallel toppling commutes with automorphisms (book lines 1372-1373, parallel toppling commutes with every graph
automorphism). -/
theorem odometer_perm (hs : G.IsSimple) (hdeg : ∀ x, 1 ≤ G.deg x) (ψ : Equiv.Perm V) (hψ : G.IsAutomorphism ψ)
    (σ : V → ℝ) (k : ℕ) : ∀ x, G.parallelOdometer (fun v => σ (ψ v)) k x = G.parallelOdometer σ k (ψ x) := by
  induction k with
  | zero => intro x; simp [parallelOdometer]
  | succ k ih =>
    intro x
    rw [G.parallelOdometer_succ_eq_posPart hdeg, G.parallelOdometer_succ_eq_posPart hdeg, sum_head G hs, sum_head G hs]
    simp only [ih]
    rw [sum_nbrs_perm G ψ hψ (fun u => G.parallelOdometer σ k u) x, deg_perm G hs ψ hψ]

/-- `σ^U_k(v) = σ(v) + Δ U_k(v)`. -/
noncomputable def cfg (σ : V → ℝ) (k : ℕ) (v : V) : ℝ := σ v + G.laplacian (G.parallelOdometer σ k) v

/-- The configurations of parallel toppling commute with automorphisms (book lines 1372-1373, parallel toppling commutes
with every graph automorphism). -/
theorem cfg_perm (hs : G.IsSimple) (hdeg : ∀ x, 1 ≤ G.deg x) (ψ : Equiv.Perm V) (hψ : G.IsAutomorphism ψ) (σ : V → ℝ)
    (k : ℕ) (x : V) : cfg G (fun v => σ (ψ v)) k x = cfg G σ k (ψ x) := by
  unfold cfg
  have : G.parallelOdometer (fun v => σ (ψ v)) k = fun v => G.parallelOdometer σ k (ψ v) :=
    funext (odometer_perm G hs hdeg ψ hψ σ k)
  rw [this, lap_perm G hs ψ hψ]

omit [DecidableEq V] in
theorem cfg_zero (σ : V → ℝ) (v : V) : cfg G σ 0 v = σ v := by
  simp [cfg, parallelOdometer, laplacian_zero]

omit [DecidableEq V] in
theorem measurable_cfg (k : ℕ) (v : V) : Measurable fun σ : V → ℝ => cfg G σ k v := by
  unfold cfg
  refine (measurable_pi_apply v).add ?_
  simp only [laplacian]
  exact Finset.measurable_sum _ fun i _ =>
    (G.measurable_parallelOdometer k (G.head v i)).sub (G.measurable_parallelOdometer k v)

/-! ### Invariant laws -/

omit [DecidableEq V] in
theorem measurable_configAct (φ : Equiv.Perm V) : Measurable (configAct φ) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

section Law

variable {Γ : Subgroup (Equiv.Perm V)} {P : Measure (V → ℝ)}

omit [DecidableEq V] in
/-- Transport of integrals along the group: if `h` is equivariant, `∫ h x = ∫ h y` whenever `y = ψ x`, `ψ ∈ Γ`. -/
theorem integral_transport (hP : IsInvariantLaw Γ P) {h : V → (V → ℝ) → ℝ} (hm : ∀ x, Measurable (h x))
    (heq : ∀ ψ ∈ Γ, ∀ x σ, h x (fun v => σ (ψ v)) = h (ψ x) σ) {x y : V} (hxy : ∃ ψ ∈ Γ, ψ x = y) :
    ∫ σ, h x σ ∂P = ∫ σ, h y σ ∂P := by
  obtain ⟨ψ, hψ, rfl⟩ := hxy
  have hinv : ψ⁻¹ ∈ Γ := Γ.inv_mem hψ
  have h1 : ∫ σ, h x (configAct ψ⁻¹ σ) ∂P = ∫ σ, h x σ ∂P := by
    rw [← integral_map (measurable_configAct ψ⁻¹).aemeasurable
      (by rw [hP ψ⁻¹ hinv]; exact (hm x).aestronglyMeasurable), hP ψ⁻¹ hinv]
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  show h x (configAct ψ⁻¹ σ) = h (ψ x) σ
  have : configAct ψ⁻¹ σ = fun v => σ (ψ v) := by funext v; simp [configAct]
  rw [this]
  exact heq ψ hψ x σ

omit [DecidableEq V] in
theorem integrable_transport (hP : IsInvariantLaw Γ P) {h : V → (V → ℝ) → ℝ} (hm : ∀ x, Measurable (h x))
    (heq : ∀ ψ ∈ Γ, ∀ x σ, h x (fun v => σ (ψ v)) = h (ψ x) σ) {x y : V} (hxy : ∃ ψ ∈ Γ, ψ x = y)
    (hx : Integrable (h x) P) : Integrable (h y) P := by
  obtain ⟨ψ, hψ, rfl⟩ := hxy
  have hinv : ψ⁻¹ ∈ Γ := Γ.inv_mem hψ
  have h1 : Integrable (fun σ => h x (configAct ψ⁻¹ σ)) P := by
    have := (integrable_map_measure (μ := P) (f := configAct ψ⁻¹) (g := h x)
      (by rw [hP ψ⁻¹ hinv]; exact (hm x).aestronglyMeasurable) (measurable_configAct ψ⁻¹).aemeasurable).1
      (by rw [hP ψ⁻¹ hinv]; exact hx)
    exact this
  refine h1.congr (ae_of_all _ fun σ => ?_)
  have : configAct ψ⁻¹ σ = fun v => σ (ψ v) := by funext v; simp [configAct]
  show h x (configAct ψ⁻¹ σ) = h (ψ x) σ
  rw [this]
  exact heq ψ hψ x σ

end Law

theorem abs_min_one_le (x : ℝ) : |min x 1| ≤ |x| + 1 := by
  rcases le_total x 1 with h | h
  · rw [min_eq_left h]; linarith [abs_nonneg x]
  · rw [min_eq_right h, abs_one]; linarith [abs_nonneg x]

theorem abs_max_sub_one_le (x : ℝ) : |max (x - 1) 0| ≤ |x| + 1 := by
  rw [abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (by positivity)
  linarith [le_abs_self x]

omit [DecidableEq V] in
theorem integrable_comp_of_abs_le {P : Measure (V → ℝ)} [IsProbabilityMeasure P] {c : (V → ℝ) → ℝ} (hcm : Measurable c)
    (hci : Integrable c P) {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ |x| + 1) :
    Integrable (fun σ => g (c σ)) P :=
  Integrable.mono' (hci.abs.add (integrable_const 1)) (hg.comp hcm).aestronglyMeasurable
    (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact hb _)

/-- The hypotheses of `p.cden` on the graph, the group and the law. -/
structure Cd (G : Digraph V) (Γ : Subgroup (Equiv.Perm V)) (P : Measure (V → ℝ)) : Prop where
  hs : G.IsSimple
  hsym : G.IsSymmetric
  hc : G.IsStronglyConnected
  hΓ : ∀ φ ∈ Γ, G.IsAutomorphism φ
  htr : ∀ x y : V, ∃ φ ∈ Γ, φ x = y
  hP : IsInvariantLaw Γ P

section Cden

variable {G} {Γ : Subgroup (Equiv.Perm V)} {P : Measure (V → ℝ)}

omit [DecidableEq V] in
theorem Cd.hdeg [Nontrivial V] (H : Cd G Γ P) : ∀ x, 1 ≤ G.deg x := one_le_deg_of_isStronglyConnected G H.hc

theorem Cd.cfg_equivariant [Nontrivial V] (H : Cd G Γ P) : ∀ ψ ∈ Γ, ∀ (k : ℕ) x σ, cfg G (fun v => σ (ψ v)) k x = cfg G σ k (ψ x) :=
  fun ψ hψ k x σ => cfg_perm G H.hs H.hdeg ψ (H.hΓ ψ hψ) σ k x

/-- A transitive group of automorphisms makes the graph regular. -/
theorem Cd.deg_eq (H : Cd G Γ P) (x y : V) : G.deg x = G.deg y := by
  obtain ⟨ψ, hψ, rfl⟩ := H.htr x y
  exact (deg_perm G H.hs ψ (H.hΓ ψ hψ) x).symm

/-- (a) of `p.cden`: `E U_k(v)` does not depend on `v` (book lines 1379-1381). -/
theorem Cd.part_a [Nontrivial V] (H : Cd G Γ P) (k : ℕ) (v w : V) :
    ∫ σ, G.parallelOdometer σ k v ∂P = ∫ σ, G.parallelOdometer σ k w ∂P :=
  integral_transport (Γ := Γ) H.hP (h := fun x σ => G.parallelOdometer σ k x)
    (fun x => G.measurable_parallelOdometer k x)
    (fun ψ hψ x σ => odometer_perm G H.hs H.hdeg ψ (H.hΓ ψ hψ) σ k x) (H.htr v w)

omit [DecidableEq V] in
/-- Every `σ^U_k(v)` is integrable (book lines 1375-1377). -/
theorem Cd.integrable_cfg [Nontrivial V] [IsProbabilityMeasure P] (H : Cd G Γ P) {o : V} (hint : Integrable (fun σ : V → ℝ => σ o) P) (k : ℕ) :
    ∀ v, Integrable (fun σ => cfg G σ k v) P := by
  induction k with
  | zero =>
    intro v
    have h0 : ∀ x, Integrable (fun σ : V → ℝ => σ x) P := fun x =>
      integrable_transport (Γ := Γ) H.hP (h := fun x σ => σ x) (fun x => measurable_pi_apply x)
        (fun ψ hψ x σ => rfl) (H.htr o x) hint
    simpa [cfg_zero] using h0 v
  | succ k ih =>
    intro v
    have hfun : (fun σ : V → ℝ => cfg G σ (k + 1) v) = fun σ =>
        min (cfg G σ k v) 1 + ∑ i : Fin (G.deg v), max (cfg G σ k (G.head v i) - 1) 0 / G.deg (G.head v i) :=
      funext fun σ => G.parallelConfig_succ H.hs H.hsym H.hdeg σ k v
    rw [hfun]
    refine Integrable.add ?_ (integrable_finsetSum _ fun i _ => ?_)
    · exact integrable_comp_of_abs_le (measurable_cfg G k v) (ih v) (g := fun x => min x 1)
        (measurable_id.min measurable_const) abs_min_one_le
    · exact (integrable_comp_of_abs_le (measurable_cfg G k (G.head v i)) (ih _) (g := fun x => max (x - 1) 0)
        ((measurable_id.sub_const 1).max measurable_const) abs_max_sub_one_le).div_const _

/-- (b) of `p.cden`: `E σ^U_k(o) = E σ(o)` (book lines 1383-1392). -/
theorem Cd.part_b [Nontrivial V] [IsProbabilityMeasure P] (H : Cd G Γ P) {o : V} (hint : Integrable (fun σ : V → ℝ => σ o) P) (k : ℕ) :
    ∫ σ, cfg G σ k o ∂P = ∫ σ, σ o ∂P := by
  have hI := H.integrable_cfg hint
  induction k with
  | zero => simp [cfg_zero]
  | succ k ih =>
    have hfun : (fun σ : V → ℝ => cfg G σ (k + 1) o) = fun σ =>
        min (cfg G σ k o) 1 + ∑ i : Fin (G.deg o), max (cfg G σ k (G.head o i) - 1) 0 / G.deg (G.head o i) :=
      funext fun σ => G.parallelConfig_succ H.hs H.hsym H.hdeg σ k o
    have hmin : Integrable (fun σ => min (cfg G σ k o) 1) P :=
      integrable_comp_of_abs_le (measurable_cfg G k o) (hI k o) (g := fun x => min x 1)
        (measurable_id.min measurable_const) abs_min_one_le
    have hmax : ∀ y, Integrable (fun σ => max (cfg G σ k y - 1) 0) P := fun y =>
      integrable_comp_of_abs_le (measurable_cfg G k y) (hI k y) (g := fun x => max (x - 1) 0)
        ((measurable_id.sub_const 1).max measurable_const) abs_max_sub_one_le
    have hterm : ∀ i : Fin (G.deg o), ∫ σ, max (cfg G σ k (G.head o i) - 1) 0 / G.deg (G.head o i) ∂P =
        (∫ σ, max (cfg G σ k o - 1) 0 ∂P) / G.deg o := by
      intro i
      rw [H.deg_eq (G.head o i) o, integral_div]
      congr 1
      exact integral_transport (Γ := Γ) H.hP (h := fun x σ => max (cfg G σ k x - 1) 0)
        (fun x => (measurable_cfg G k x |>.sub_const 1).max measurable_const)
        (fun ψ hψ x σ => by simp only [H.cfg_equivariant ψ hψ k x σ]) (H.htr (G.head o i) o)
    have hdo : (0 : ℝ) < G.deg o := by exact_mod_cast H.hdeg o
    rw [hfun, integral_add hmin (integrable_finsetSum _ fun i _ => (hmax _).div_const _),
      integral_finsetSum _ fun i _ => (hmax _).div_const _]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hdo.ne', ← integral_add hmin (hmax o)]
    rw [← ih]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only
    linarith [par_sub_max_eq_min (cfg G σ k o)]

end Cden

/-! ### Order preservation and the stable limit -/

omit [DecidableEq V] in
/-- Parallel toppling preserves the pointwise order of configurations (book lines 1370-1371). -/
theorem cfg_mono (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ x, 1 ≤ G.deg x) {η σ : V → ℝ}
    (h : ∀ v, η v ≤ σ v) (k : ℕ) : ∀ v, cfg G η k v ≤ cfg G σ k v := by
  induction k with
  | zero => intro v; simpa [cfg_zero] using h v
  | succ k ih =>
    intro v
    have e1 := G.parallelConfig_succ hs hsym hdeg η k v
    have e2 := G.parallelConfig_succ hs hsym hdeg σ k v
    show η v + G.laplacian (G.parallelOdometer η (k + 1)) v ≤ σ v + G.laplacian (G.parallelOdometer σ (k + 1)) v
    rw [e1, e2]
    refine add_le_add (min_le_min (ih v) le_rfl) (Finset.sum_le_sum fun i _ => ?_)
    exact div_le_div_of_nonneg_right (max_le_max (sub_le_sub_right (ih (G.head v i)) 1) le_rfl) (Nat.cast_nonneg _)

omit [DecidableEq V] in
/-- On a regular graph, parallel toppling started below the constant `M ≥ 1` stays below `M` (book lines 1371-1372). -/
theorem cfg_le_const (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ x, 1 ≤ G.deg x)
    (hreg : ∀ x y, G.deg x = G.deg y) {M : ℝ} (hM : 1 ≤ M) {η : V → ℝ} (h : ∀ v, η v ≤ M) (k : ℕ) :
    ∀ v, cfg G η k v ≤ M := by
  induction k with
  | zero => intro v; simpa [cfg_zero] using h v
  | succ k ih =>
    intro v
    show η v + G.laplacian (G.parallelOdometer η (k + 1)) v ≤ M
    rw [G.parallelConfig_succ hs hsym hdeg η k v]
    have hdv : (0 : ℝ) < G.deg v := by exact_mod_cast hdeg v
    have h1 : ∑ i : Fin (G.deg v), max (η (G.head v i) + G.laplacian (G.parallelOdometer η k) (G.head v i) - 1) 0 /
        G.deg (G.head v i) ≤ ∑ _i : Fin (G.deg v), (M - 1) / G.deg v := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hreg (G.head v i) v]
      exact div_le_div_of_nonneg_right (max_le (by have := ih (G.head v i); unfold cfg at this; linarith) (by linarith)) hdv.le
    have h2 : ∑ _i : Fin (G.deg v), (M - 1) / (G.deg v : ℝ) = M - 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    have h3 : min (η v + G.laplacian (G.parallelOdometer η k) v) 1 ≤ 1 := min_le_right _ _
    linarith

/-- The final configuration of a stabilizing configuration, `σ + Δ u_∞`. -/
noncomputable def stableFinal (σ : V → ℝ) (x : V) : ℝ := σ x + G.laplacian (fun y => (G.divOdometerInf σ y).toReal) x

section Stable

variable (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Nontrivial V]

include hs hsym hc

omit hsym in
theorem lim_eq_inf {σ : V → ℝ} (hσ : G.DivStabilizes σ) {v : ℕ → V} (hv : IsThorough v) (x : V) :
    G.divOdometerLim σ v x = G.divOdometerInf σ x := by
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  obtain ⟨hfin, hmem, -⟩ := G.divOdometerLim_isLeast hs hdeg σ hσ v hv
  apply le_antisymm
  · exact le_iInf₂ fun f hf => G.divOdometerLim_le_of_mem_divF hdeg σ f hf v x
  · unfold divOdometerInf
    refine (iInf₂_le (fun x => (G.divOdometerLim σ v x).toReal) hmem).trans ?_
    rw [ENNReal.ofReal_toReal (hfin x).ne]

omit hsym in
theorem inf_mem_divF {σ : V → ℝ} (hσ : G.DivStabilizes σ) :
    (fun x => (G.divOdometerInf σ x).toReal) ∈ G.divF σ := by
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  obtain ⟨v, hv, hfin⟩ := id hσ
  have := (G.divOdometerLim_isLeast hs hdeg σ hσ v hv).2.1
  have e : (fun x => (G.divOdometerInf σ x).toReal) = fun x => (G.divOdometerLim σ v x).toReal :=
    funext fun x => by rw [lim_eq_inf G hs hc hσ hv x]
  rw [e]; exact this

omit hsym in
theorem inf_lt_top {σ : V → ℝ} (hσ : G.DivStabilizes σ) (x : V) : G.divOdometerInf σ x < ⊤ :=
  lt_of_le_of_lt (iInf₂_le _ (inf_mem_divF G hs hc hσ)) ENNReal.ofReal_lt_top

omit hsym in
theorem stableFinal_le_one {σ : V → ℝ} (hσ : G.DivStabilizes σ) (x : V) : stableFinal G σ x ≤ 1 :=
  Pi.le_def.1 (inf_mem_divF G hs hc hσ).2 x

omit hsym in
theorem divFinal_eq_stableFinal {σ : V → ℝ} (hσ : G.DivStabilizes σ) {v : ℕ → V} (hv : IsThorough v) (x : V) :
    G.divFinal σ v x = stableFinal G σ x := by
  unfold divFinal stableFinal
  have e : (fun x => (G.divOdometerLim σ v x).toReal) = fun x => (G.divOdometerInf σ x).toReal :=
    funext fun x => by rw [lim_eq_inf G hs hc hσ hv x]
  rw [Pi.add_apply, e]

theorem tendsto_cfg {σ : V → ℝ} (hσ : G.DivStabilizes σ) (x : V) :
    Filter.Tendsto (fun k => cfg G σ k x) Filter.atTop (nhds (stableFinal G σ x)) := by
  have hU : ∀ y, Filter.Tendsto (fun k => G.parallelOdometer σ k y) Filter.atTop (nhds (G.divOdometerInf σ y).toReal) := by
    intro y
    have hsup : G.divOdometerInf σ y = ⨆ k, ENNReal.ofReal (G.parallelOdometer σ k y) :=
      (G.procOdometer_parallelProc_eq_divOdometerInf hs hsym hc σ y).symm.trans (G.procOdometer_parallelProc σ y)
    have hmono : Monotone (fun k => ENNReal.ofReal (G.parallelOdometer σ k y)) := fun a b hab =>
      ENNReal.ofReal_le_ofReal (Pi.le_def.1 (G.parallelOdometer_mono σ hab) y)
    have h1 : Filter.Tendsto (fun k => ENNReal.ofReal (G.parallelOdometer σ k y)) Filter.atTop (nhds (G.divOdometerInf σ y)) := by
      rw [hsup]; exact tendsto_atTop_iSup hmono
    have h2 := (ENNReal.tendsto_toReal (inf_lt_top G hs hc hσ y).ne).comp h1
    exact h2.congr fun k => ENNReal.toReal_ofReal (Pi.le_def.1 (G.parallelOdometer_nonneg σ k) y)
  have key : Filter.Tendsto (fun k => σ x + ((∑ i : Fin (G.deg x), G.parallelOdometer σ k (G.head x i))
      - (G.deg x : ℝ) * G.parallelOdometer σ k x)) Filter.atTop
      (nhds (σ x + ((∑ i : Fin (G.deg x), (G.divOdometerInf σ (G.head x i)).toReal)
        - (G.deg x : ℝ) * (G.divOdometerInf σ x).toReal))) :=
    tendsto_const_nhds.add
      ((tendsto_finsetSum Finset.univ fun i _ => hU (G.head x i)).sub ((hU x).const_mul (G.deg x : ℝ)))
  have e : (fun k => cfg G σ k x) = fun k => σ x + ((∑ i : Fin (G.deg x), G.parallelOdometer σ k (G.head x i))
      - (G.deg x : ℝ) * G.parallelOdometer σ k x) := by
    funext k; unfold cfg; rw [laplacian_apply_eq]
  have e' : stableFinal G σ x = σ x + ((∑ i : Fin (G.deg x), (G.divOdometerInf σ (G.head x i)).toReal)
      - (G.deg x : ℝ) * (G.divOdometerInf σ x).toReal) := by
    unfold stableFinal; rw [laplacian_apply_eq]
  rw [e, e']; exact key

omit hs hsym hc in
/-- Stabilization is finiteness of the parallel odometer at any one vertex. -/
theorem stabilizes_iff_sup (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (o : V) (σ : V → ℝ) :
    G.DivStabilizes σ ↔ (⨆ k, ENNReal.ofReal (G.parallelOdometer σ k o)) < ⊤ := by
  have hsup : G.divOdometerInf σ o = ⨆ k, ENNReal.ofReal (G.parallelOdometer σ k o) :=
    (G.procOdometer_parallelProc_eq_divOdometerInf hs hsym hc σ o).symm.trans (G.procOdometer_parallelProc σ o)
  rw [← hsup, G.divStabilizes_iff_nonempty hs hc]
  constructor
  · rintro ⟨f, hf⟩
    exact lt_of_le_of_lt (iInf₂_le f hf) ENNReal.ofReal_lt_top
  · intro hlt
    by_contra hne
    have hemp : G.divF σ = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have : G.divOdometerInf σ o = ⊤ := by unfold divOdometerInf; simp [hemp]
    exact absurd hlt (by rw [this]; exact lt_irrefl _)

omit hs hsym hc in
theorem measurableSet_stabilizes (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (o : V) :
    MeasurableSet {σ : V → ℝ | G.DivStabilizes σ} := by
  have hmeas : Measurable fun σ : V → ℝ => ⨆ k, ENNReal.ofReal (G.parallelOdometer σ k o) :=
    Measurable.iSup fun k => ENNReal.measurable_ofReal.comp (G.measurable_parallelOdometer k o)
  have : {σ : V → ℝ | G.DivStabilizes σ} = {σ | (⨆ k, ENNReal.ofReal (G.parallelOdometer σ k o)) < ⊤} := by
    ext σ
    exact stabilizes_iff_sup G hs hsym hc o σ
  rw [this]
  exact measurableSet_lt hmeas measurable_const

end Stable

/-! ### Parts (c) and (d) -/

section Final

variable {G : Digraph V} {Γ : Subgroup (Equiv.Perm V)} {P : Measure (V → ℝ)}

/-- Coordinatewise clipping at `M`: the configuration `min {σ, M}`. -/
def clipC (M : ℝ) (σ : V → ℝ) : V → ℝ := fun v => min (σ v) M

omit [DecidableEq V] in
theorem measurable_clipC (M : ℝ) : Measurable (clipC (V := V) M) :=
  measurable_pi_lambda _ fun v => (measurable_pi_apply v).min measurable_const

omit [DecidableEq V] in
/-- The law of `min {σ, M}` is again `Γ`-invariant (book lines 1401-1402). -/
theorem invariant_clip (hP : IsInvariantLaw Γ P) (M : ℝ) : IsInvariantLaw Γ (P.map (clipC M)) := by
  intro φ hφ
  rw [Measure.map_map (measurable_configAct φ) (measurable_clipC M),
    show configAct φ ∘ clipC M = clipC M ∘ configAct φ from rfl,
    ← Measure.map_map (measurable_clipC M) (measurable_configAct φ), hP φ hφ]

omit [DecidableEq V] in
theorem integrable_min_const [IsFiniteMeasure P] {c : (V → ℝ) → ℝ} (hcm : Measurable c) (hci : Integrable c P) (M : ℝ) :
    Integrable (fun σ => min (c σ) M) P := by
  refine Integrable.mono' (hci.abs.add (integrable_const |M|)) ((hcm.min measurable_const).aestronglyMeasurable)
    (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.add_apply]
  constructor
  · exact le_min (by linarith [neg_abs_le (c σ), abs_nonneg M]) (by linarith [neg_abs_le M, abs_nonneg (c σ)])
  · linarith [min_le_left (c σ) M, le_abs_self (c σ), abs_nonneg M]

theorem Cd.clip_part_b [Nontrivial V] [IsProbabilityMeasure P] (H : Cd G Γ P) {o : V}
    (hint : Integrable (fun σ : V → ℝ => σ o) P) (M : ℝ) (k : ℕ) :
    ∫ σ, cfg G (clipC M σ) k o ∂P = ∫ σ, min (σ o) M ∂P ∧ Integrable (fun σ => cfg G (clipC M σ) k o) P := by
  haveI : IsProbabilityMeasure (P.map (clipC M)) := Measure.isProbabilityMeasure_map (measurable_clipC M).aemeasurable
  have hint' : Integrable (fun σ : V → ℝ => σ o) (P.map (clipC M)) := by
    rw [integrable_map_measure (measurable_pi_apply o).aestronglyMeasurable (measurable_clipC M).aemeasurable]
    exact integrable_min_const (measurable_pi_apply o) hint M
  have HQ : Cd G Γ (P.map (clipC M)) := ⟨H.hs, H.hsym, H.hc, H.hΓ, H.htr, invariant_clip H.hP M⟩
  refine ⟨?_, ?_⟩
  · have h1 := HQ.part_b hint' k
    rw [integral_map (measurable_clipC M).aemeasurable (measurable_cfg G k o).aestronglyMeasurable,
      integral_map (measurable_clipC M).aemeasurable (measurable_pi_apply o).aestronglyMeasurable] at h1
    exact h1
  · exact (integrable_map_measure (measurable_cfg G k o).aestronglyMeasurable
      (measurable_clipC M).aemeasurable).1 (HQ.integrable_cfg hint' k o)

/-- (c) of `p.cden` for the stable limit (book lines 1394-1420). -/
theorem Cd.part_c [Nontrivial V] [IsProbabilityMeasure P] (H : Cd G Γ P) {o : V}
    (hint : Integrable (fun σ : V → ℝ => σ o) P) (hae : ∀ᵐ σ ∂P, G.DivStabilizes σ) :
    ∫ σ, stableFinal G σ o ∂P = ∫ σ, σ o ∂P := by
  have hI := H.integrable_cfg hint
  have key : ∀ M : ℝ, 1 ≤ M → ∫ σ, min (σ o) M ∂P ≤ ∫ σ, stableFinal G σ o ∂P ∧
      ∫ σ, stableFinal G σ o ∂P ≤ ∫ σ, σ o ∂P := by
    intro M hM
    have hlow : ∀ k, ∫ σ, min (σ o) M ∂P ≤ ∫ σ, min (cfg G σ k o) M ∂P := by
      intro k
      obtain ⟨he, hi⟩ := H.clip_part_b hint M k
      rw [← he]
      refine integral_mono hi (integrable_min_const (measurable_cfg G k o) (hI k o) M) fun σ => ?_
      exact le_min (cfg_mono G H.hs H.hsym H.hdeg (fun v => min_le_left (σ v) M) k o)
        (cfg_le_const G H.hs H.hsym H.hdeg H.deg_eq hM (fun v => min_le_right (σ v) M) k o)
    have hup : ∀ k, ∫ σ, min (cfg G σ k o) M ∂P ≤ ∫ σ, σ o ∂P := by
      intro k
      rw [← H.part_b hint k]
      exact integral_mono (integrable_min_const (measurable_cfg G k o) (hI k o) M) (hI k o)
        fun σ => min_le_left _ _
    have hlim : Filter.Tendsto (fun k => ∫ σ, min (cfg G σ k o) M ∂P) Filter.atTop
        (nhds (∫ σ, stableFinal G σ o ∂P)) := by
      have heq : ∫ σ, min (stableFinal G σ o) M ∂P = ∫ σ, stableFinal G σ o ∂P :=
        integral_congr_ae (hae.mono fun σ hσ =>
          min_eq_left ((stableFinal_le_one G H.hs H.hc hσ o).trans hM))
      rw [← heq]
      refine tendsto_integral_of_dominated_convergence (fun σ => |σ o| + M)
        (fun k => ((measurable_cfg G k o).min measurable_const).aestronglyMeasurable)
        (hint.abs.add (integrable_const M)) (fun k => ae_of_all _ fun σ => ?_)
        (hae.mono fun σ hσ => (tendsto_cfg G H.hs H.hsym H.hc hσ o).min tendsto_const_nhds)
      have h1 : min (σ o) 1 ≤ cfg G σ k o := G.min_le_parallelConfig H.hs H.hsym H.hdeg σ k o
      have h2 : -|σ o| ≤ min (σ o) 1 := le_min (neg_abs_le _) (by linarith [abs_nonneg (σ o)])
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact le_min (by linarith [abs_nonneg (σ o)]) (by linarith [abs_nonneg (σ o)])
      · linarith [min_le_right (cfg G σ k o) M, abs_nonneg (σ o)]
    exact ⟨ge_of_tendsto' hlim hlow, le_of_tendsto' hlim hup⟩
  refine le_antisymm (key 1 le_rfl).2 ?_
  have hlim2 : Filter.Tendsto (fun n : ℕ => ∫ σ, min (σ o) ((n : ℝ) + 1) ∂P) Filter.atTop (nhds (∫ σ, σ o ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun σ => |σ o|)
      (fun n => ((measurable_pi_apply o).min measurable_const).aestronglyMeasurable) hint.abs
      (fun n => ae_of_all _ fun σ => ?_) (ae_of_all _ fun σ => ?_)
    · rw [Real.norm_eq_abs]
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rcases le_total (σ o) ((n : ℝ) + 1) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        exact h.trans (le_abs_self _)
    · obtain ⟨n0, hn0⟩ := exists_nat_ge (σ o)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop n0] with n hn
      have : (n0 : ℝ) ≤ n := Nat.cast_le.2 hn
      exact (min_eq_left (by linarith)).symm
  exact le_of_tendsto' hlim2 fun n => (key ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1

theorem Cd.ae_stabilizes [Nontrivial V] [IsProbabilityMeasure P] (H : Cd G Γ P) (o : V)
    (h : P {σ | G.DivStabilizes σ} = 1) : ∀ᵐ σ ∂P, G.DivStabilizes σ := by
  have hm := measurableSet_stabilizes G H.hs H.hsym H.hc o
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff hm).2 h

/-- The stable limit `σ_∞(o)` is integrable when `σ` stabilizes almost surely. -/
theorem Cd.integrable_stable [Nontrivial V] [IsProbabilityMeasure P] (H : Cd G Γ P) {o : V}
    (hint : Integrable (fun σ : V → ℝ => σ o) P) (hae : ∀ᵐ σ ∂P, G.DivStabilizes σ) :
    Integrable (fun σ => stableFinal G σ o) P := by
  have hmeas : AEMeasurable (fun σ => stableFinal G σ o) P :=
    aemeasurable_of_tendsto_metrizable_ae Filter.atTop (fun k => (measurable_cfg G k o).aemeasurable)
      (hae.mono fun σ hσ => tendsto_cfg G H.hs H.hsym H.hc hσ o)
  have hbd : ∀ᵐ σ ∂P, ‖stableFinal G σ o‖ ≤ |σ o| + 1 := hae.mono fun σ hσ => by
    have hlow : min (σ o) 1 ≤ stableFinal G σ o :=
      ge_of_tendsto' (tendsto_cfg G H.hs H.hsym H.hc hσ o) fun k => G.min_le_parallelConfig H.hs H.hsym H.hdeg σ k o
    have h2 : -|σ o| ≤ min (σ o) 1 := le_min (neg_abs_le _) (by linarith [abs_nonneg (σ o)])
    have hup := stableFinal_le_one G H.hs H.hc hσ o
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [abs_nonneg (σ o)]
  exact Integrable.mono' (hint.abs.add (integrable_const 1)) hmeas.aestronglyMeasurable hbd

/-- Part (d) at one vertex (book lines 1422-1424). -/
theorem Cd.stable_ae_one [Nontrivial V] [IsProbabilityMeasure P] (H : Cd G Γ P) {o : V}
    (hint : Integrable (fun σ : V → ℝ => σ o) P) (hmean : ∫ σ, σ o ∂P = 1) (hae : ∀ᵐ σ ∂P, G.DivStabilizes σ) :
    ∀ᵐ σ ∂P, stableFinal G σ o = 1 := by
  have hc := H.part_c hint hae
  have hi := H.integrable_stable hint hae
  have hnn : 0 ≤ᵐ[P] fun σ => 1 - stableFinal G σ o :=
    hae.mono fun σ hσ => sub_nonneg.2 (stableFinal_le_one G H.hs H.hc hσ o)
  have h0 : ∫ σ, (1 - stableFinal G σ o) ∂P = 0 := by
    rw [integral_sub (integrable_const 1) hi, hc, hmean]; simp
  have := (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const 1).sub hi)).1 h0
  filter_upwards [this] with σ hσ
  have h' : 1 - stableFinal G σ o = 0 := hσ
  linarith

/-- (d) of `p.cden` for the stable limit (book lines 1422-1427). -/
theorem Cd.part_d [Nontrivial V] [IsProbabilityMeasure P] (H : Cd G Γ P) {o : V}
    (hint : Integrable (fun σ : V → ℝ => σ o) P) (hmean : ∫ σ, σ o ∂P = 1) (hae : ∀ᵐ σ ∂P, G.DivStabilizes σ) :
    ∀ᵐ σ ∂P, (∀ x, stableFinal G σ x = 1) ∧
      G.laplacian (fun y => (G.divOdometerInf σ y).toReal) = 1 - σ := by
  haveI := G.countable_of_isStronglyConnected H.hc
  have hx : ∀ x, ∀ᵐ σ ∂P, stableFinal G σ x = 1 := fun x => by
    have hxi : Integrable (fun σ : V → ℝ => σ x) P :=
      integrable_transport (Γ := Γ) H.hP (h := fun x σ => σ x) (fun x => measurable_pi_apply x)
        (fun ψ hψ x σ => rfl) (H.htr o x) hint
    have hxm : ∫ σ, σ x ∂P = 1 := by
      have := integral_transport (Γ := Γ) H.hP (h := fun x σ => σ x) (fun x => measurable_pi_apply x)
        (fun ψ hψ x σ => rfl) (H.htr o x)
      exact this.symm.trans hmean
    exact H.stable_ae_one hxi hxm hae
  filter_upwards [ae_all_iff.2 hx] with σ hσ
  refine ⟨hσ, funext fun x => ?_⟩
  have h1 := hσ x
  unfold stableFinal at h1
  simp only [Pi.sub_apply, Pi.one_apply]
  linarith

end Final

end CriticalDensity
end LaplacianGrowth
