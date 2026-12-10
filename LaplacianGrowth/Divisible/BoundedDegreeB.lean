import LaplacianGrowth.Divisible.BoundedDegree
import LaplacianGrowth.Divisible.QuantileCoupling

/-!
# Part (b) of `t.divsand-bounded-degree`, Step 1 (`chapter-divisible-sandpile.tex`, lines 1112-1168)

Deterministic ingredients of Step 1 ("the expected odometers tend to infinity"): monotonicity of the parallel odometer in the masses,
the linear bound `U_n ≤ C n`, and the iteration `U_{n+N} ≥ Z_N + P^N U_n` of `U_{k+1} ≥ ζ + P U_k` (book lines 1152-1155).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

namespace LaplacianGrowth.BoundedDegreeB

open Digraph DiracPlusOne BoundedDegree

variable {V : Type u} [DecidableEq V] (G : Digraph V)

/-- The transition operator of simple random walk, `P f(x) = deg(x)⁻¹ ∑_{y ∼ x} f(y)` (book line 1152). -/
noncomputable def Pop (f : V → ℝ) (x : V) : ℝ := (∑ i : Fin (G.deg x), f (G.head x i)) / G.deg x

omit [DecidableEq V] in
theorem Pop_mono {f g : V → ℝ} (h : ∀ y, f y ≤ g y) (x : V) : Pop G f x ≤ Pop G g x :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (Nat.cast_nonneg _)

omit [DecidableEq V] in
theorem Pop_finset_sum {ι : Type*} (s : Finset ι) (g : ι → V → ℝ) (x : V) :
    Pop G (fun y => ∑ j ∈ s, g j y) x = ∑ j ∈ s, Pop G (g j) x := by
  unfold Pop
  rw [Finset.sum_comm, Finset.sum_div]

omit [DecidableEq V] in
theorem Pop_add (f g : V → ℝ) (x : V) : Pop G (fun y => f y + g y) x = Pop G f x + Pop G g x := by
  unfold Pop
  rw [Finset.sum_add_distrib, add_div]

omit [DecidableEq V] in
/-- The recursion of the parallel odometer: `U_{k+1} ≥ ζ + P U_k` (book lines 1152-1154, from `eq:bellman0` with the positive part dropped). -/
theorem odometer_succ_ge (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (k : ℕ) (x : V) :
    Pop G (G.parallelOdometer σ k) x + (σ x - 1) / G.deg x ≤ G.parallelOdometer σ (k + 1) x := by
  rw [G.parallelOdometer_succ_eq_posPart hdeg σ k x]
  exact le_max_left _ _

omit [DecidableEq V] in
/-- Iterating `U_{k+1} ≥ ζ + P U_k` gives `U_{n+N} ≥ ∑_{j<N} P^j ζ + P^N U_n` (book lines 1154-1155). -/
theorem odometer_iterate_ge (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (n N : ℕ) (x : V) :
    (∑ j ∈ Finset.range N, (Pop G)^[j] (fun v => (σ v - 1) / G.deg v) x) + (Pop G)^[N] (G.parallelOdometer σ n) x ≤
      G.parallelOdometer σ (n + N) x := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    have h1 := odometer_succ_ge G hdeg σ (n + N) x
    have h2 := Pop_mono G ih x
    rw [Pop_add, Pop_finset_sum] at h2
    rw [Finset.sum_range_succ', Function.iterate_succ_apply', ← add_assoc]
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
    linarith

/-- `P^j f(x) = ∑_v P_x{X_j = v} f(v)`, with the sum over any finite set containing the points reachable in `j` steps. -/
theorem iterate_Pop_eq (hdeg : ∀ x, 0 < G.deg x) (f : V → ℝ) (j : ℕ) :
    ∀ (x : V) (T : Finset V), Rset G j x ⊆ T → (Pop G)^[j] f x = ∑ v ∈ T, (pj G j x v).toReal * f v := by
  induction j with
  | zero =>
    intro x T hT
    have hx : x ∈ T := hT (by simp [Rset])
    simp only [Function.iterate_zero, id, pj_zero]
    rw [Finset.sum_eq_single x]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · intro h; exact absurd hx h
  | succ j ih =>
    intro x T hT
    rw [Function.iterate_succ_apply']
    have hd : (0 : ℝ) < G.deg x := by exact_mod_cast hdeg x
    show (∑ i : Fin (G.deg x), (Pop G)^[j] f (G.head x i)) / G.deg x = _
    have h1 : ∀ i : Fin (G.deg x), (Pop G)^[j] f (G.head x i) =
        ∑ v ∈ T, (pj G j (G.head x i) v).toReal * f v := fun i =>
      ih _ T ((Rset_mono_head G i).trans hT)
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pj_succ G j x v (hdeg x), ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.2 (by exact_mod_cast (hdeg x).ne')) (pj_ne_top G j _ v), Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    field_simp

/-- `∑_{j<N} P^j ζ(x) = Z_N(x)` for `ζ = (σ - 1)/deg`. -/
theorem sum_iterate_Pop_eq_Zn (hdeg : ∀ x, 0 < G.deg x) (σ : V → ℝ) (N : ℕ) (x : V) :
    ∑ j ∈ Finset.range N, (Pop G)^[j] (fun v => (σ v - 1) / G.deg v) x = Zn G N x σ := by
  have h1 : ∀ j ∈ Finset.range N, (Pop G)^[j] (fun v => (σ v - 1) / G.deg v) x =
      ∑ v ∈ Sset G N x, (pj G j x v).toReal * ((σ v - 1) / G.deg v) := fun j hj =>
    iterate_Pop_eq G hdeg _ j x _ (Rset_subset_Sset G (Finset.mem_range.1 hj) x)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  unfold Zn hh qj
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `P^N f(x) = ∑_y P_x{X_N = y} f(y)` with weights summing to `1`. -/
theorem iterate_Pop_weights (hdeg : ∀ x, 0 < G.deg x) (f : V → ℝ) (N : ℕ) (x : V) :
    (Pop G)^[N] f x = ∑ y ∈ Rset G N x, (pj G N x y).toReal * f y :=
  iterate_Pop_eq G hdeg f N x _ subset_rfl

theorem sum_weights (hdeg : ∀ x, 0 < G.deg x) (N : ℕ) (x : V) : ∑ y ∈ Rset G N x, (pj G N x y).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun y _ => pj_ne_top G N x y, sum_pj_Rset G hdeg N x]; simp

/-- Book lines 1154-1155: `U_{n+N}(x) ≥ Z_N(x) + ∑_y P_x{X_N = y} U_n(y)`. -/
theorem odometer_add_ge (hdeg : ∀ x, 0 < G.deg x) (σ : V → ℝ) (n N : ℕ) (x : V) :
    Zn G N x σ + ∑ y ∈ Rset G N x, (pj G N x y).toReal * G.parallelOdometer σ n y ≤
      G.parallelOdometer σ (n + N) x := by
  have := odometer_iterate_ge G (fun x => hdeg x) σ n N x
  rwa [sum_iterate_Pop_eq_Zn G hdeg, iterate_Pop_weights G hdeg] at this

omit [DecidableEq V] in
/-- `U_k` is nondecreasing in the masses. -/
theorem odometer_mono_sigma (hdeg : ∀ x, 1 ≤ G.deg x) {σ σ' : V → ℝ} (h : ∀ v, σ v ≤ σ' v) (k : ℕ) :
    ∀ x, G.parallelOdometer σ k x ≤ G.parallelOdometer σ' k x := by
  induction k with
  | zero => intro x; simp [parallelOdometer]
  | succ k ih =>
    intro x
    rw [G.parallelOdometer_succ_eq_posPart hdeg σ, G.parallelOdometer_succ_eq_posPart hdeg σ']
    refine max_le_max (add_le_add (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ih _)
      (Nat.cast_nonneg _)) (div_le_div_of_nonneg_right (by linarith [h x]) (Nat.cast_nonneg _))) le_rfl

omit [DecidableEq V] in
/-- The linear bound: if `(σ v - 1)/deg v ≤ C` for all `v` (`C ≥ 0`), then `U_k ≤ C k` (book line 1116, `m_n ≤ C₀ n`). -/
theorem odometer_le_linear (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ v, (σ v - 1) / G.deg v ≤ C) (k : ℕ) : ∀ x, G.parallelOdometer σ k x ≤ C * k := by
  induction k with
  | zero => intro x; simp [parallelOdometer]
  | succ k ih =>
    intro x
    rw [G.parallelOdometer_succ_eq_posPart hdeg σ]
    have hd : (0 : ℝ) < G.deg x := by exact_mod_cast hdeg x
    refine max_le ?_ (by positivity)
    have h1 : (∑ i : Fin (G.deg x), G.parallelOdometer σ k (G.head x i)) / G.deg x ≤ C * k := by
      rw [div_le_iff₀ hd]
      calc ∑ i : Fin (G.deg x), G.parallelOdometer σ k (G.head x i) ≤ ∑ _i : Fin (G.deg x), C * k :=
            Finset.sum_le_sum fun i _ => ih _
        _ = C * k * G.deg x := by simp; ring
    have := hC x
    push_cast
    linarith

/-- `∑_v 𝒢_{<N}(x, v) ≥ N / deg_max` (book lines 1029-1030: "the sum lies between `n/deg_max` and `n`"). -/
theorem N_div_le_sum_hh (hdeg : ∀ x, 0 < G.deg x) {D : ℕ} (hD : ∀ v, G.deg v ≤ D) (N : ℕ) (x : V) :
    (N : ℝ) / D ≤ ∑ v ∈ Sset G N x, hh G N x v := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (hdeg x).trans_le (hD x)
  rw [div_le_iff₀ (by linarith), mul_comm]
  calc (N : ℝ) = ∑ v ∈ Sset G N x, (G.deg v : ℝ) * hh G N x v := (sum_deg_hh G hdeg N x).symm
    _ ≤ ∑ v ∈ Sset G N x, (D : ℝ) * hh G N x v := Finset.sum_le_sum fun v _ => by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD v) (hh_nonneg G N x v)
    _ = D * ∑ v ∈ Sset G N x, hh G N x v := by rw [Finset.mul_sum]

/-- Fact 2 of Step 1 (book lines 1134-1137): if every mass within distance `< N` of `x` is at most `1 - ε`, then `Z_N(x) ≤ -ε N / deg_max`. -/
theorem Zn_le_of_masses_le (hdeg : ∀ x, 0 < G.deg x) {D : ℕ} (hD : ∀ v, G.deg v ≤ D) (N : ℕ) (x : V) {ε : ℝ}
    (hε : 0 ≤ ε) {σ : V → ℝ} (hσ : ∀ v ∈ Sset G N x, σ v ≤ 1 - ε) : Zn G N x σ ≤ -(ε * N / D) := by
  have h1 : Zn G N x σ ≤ ∑ v ∈ Sset G N x, hh G N x v * (-ε) :=
    Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (by linarith [hσ v hv]) (hh_nonneg G N x v)
  rw [← Finset.sum_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (N_div_le_sum_hh G hdeg hD N x) hε
  rw [mul_div_assoc]
  nlinarith

/-- The number of vertices reachable in `k` steps is at most `D^k`. -/
theorem card_Rset_le {D : ℕ} (hD : ∀ v, G.deg v ≤ D) (k : ℕ) : ∀ w : V, (Rset G k w).card ≤ D ^ k := by
  induction k with
  | zero => intro w; simp [Rset]
  | succ k ih =>
    intro w
    calc (Rset G (k + 1) w).card ≤ ∑ u ∈ (Finset.univ.image (G.head w)), (Rset G k u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ (Finset.univ.image (G.head w)), D ^ k := Finset.sum_le_sum fun u _ => ih u
      _ = (Finset.univ.image (G.head w)).card * D ^ k := by simp
      _ ≤ D * D ^ k := Nat.mul_le_mul_right _ ((Finset.card_image_le).trans (by simpa using hD w))
      _ = D ^ (k + 1) := by ring

/-- The ball of radius `N` has at most `N D^N` vertices (book lines 1126-1127, "at most `N deg_max^N` vertices"; for `D ≥ 1`). -/
theorem card_Sset_le {D : ℕ} (hD1 : 1 ≤ D) (hD : ∀ v, G.deg v ≤ D) (N : ℕ) (x : V) : (Sset G N x).card ≤ N * D ^ N := by
  calc (Sset G N x).card ≤ ∑ k ∈ Finset.range N, (Rset G k x).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range N, D ^ N := Finset.sum_le_sum fun k hk =>
        (card_Rset_le G hD k x).trans (Nat.pow_le_pow_right hD1 (Finset.mem_range.1 hk).le)
    _ = N * D ^ N := by simp

/-- Book lines 1121-1123: since `σ` is not a.s. constant and has mean `1`, there is `ε > 0` with `p_ε = P{σ ≤ 1 - ε} > 0`. -/
theorem exists_eps (ν : Measure ℝ) [IsProbabilityMeasure ν] {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) (hμ : ∫ s, s ∂ν = 1)
    (hnc : ¬ ∃ c : ℝ, ∀ᵐ s ∂ν, s = c) : ∃ ε : ℝ, 0 < ε ∧ 0 < ν {s | s ≤ 1 - ε} := by
  by_contra hcon
  push Not at hcon
  have hint : Integrable (fun s : ℝ => s) ν :=
    Integrable.of_bound (C := C) aestronglyMeasurable_id (hC.mono fun s h => by simpa [Real.norm_eq_abs] using h)
  have hnull : ν {s | s < 1} = 0 := by
    have : {s : ℝ | s < 1} = ⋃ k : ℕ, {s | s ≤ 1 - 1 / ((k : ℝ) + 1)} := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro hs
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hs)
        exact ⟨k, by linarith⟩
      · rintro ⟨k, hk⟩
        have : 0 < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    rw [this]
    refine measure_iUnion_null fun k => ?_
    have := hcon (1 / ((k : ℝ) + 1)) (by positivity)
    exact le_antisymm this zero_le
  have hge : ∀ᵐ s ∂ν, 0 ≤ s - 1 := by
    have : ∀ᵐ s ∂ν, ¬ s < 1 := measure_eq_zero_iff_ae_notMem.1 hnull
    filter_upwards [this] with s hs
    linarith [not_lt.1 hs]
  have h0 : ∫ s, (s - 1) ∂ν = 0 := by
    rw [integral_sub hint (integrable_const 1), hμ]; simp
  have := (integral_eq_zero_iff_of_nonneg_ae hge (hint.sub (integrable_const 1))).1 h0
  exact hnc ⟨1, by filter_upwards [this] with s hs; simpa [sub_eq_zero] using hs⟩

omit [DecidableEq V] in
/-- `P(A_x) = p_ε^{|S|}` for the event `A = {σ v ≤ c for all v ∈ S}` (book lines 1126-1127). -/
theorem measure_masses_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : Finset V) (c : ℝ) :
    iidLaw V ν {σ | ∀ v ∈ S, σ v ≤ c} = ν {s | s ≤ c} ^ S.card := by
  have hind : iIndepFun (fun (v : V) (σ : V → ℝ) => σ v) (iidLaw V ν) :=
    iIndepFun_infinitePi (P := fun _ : V => ν) (X := fun _ s => s) (fun _ => measurable_id)
  have h1 := hind.measure_inter_preimage_eq_mul S (sets := fun _ => Set.Iic c) (fun _ _ => measurableSet_Iic)
  have h2 : {σ : V → ℝ | ∀ v ∈ S, σ v ≤ c} = ⋂ v ∈ S, (fun σ : V → ℝ => σ v) ⁻¹' Set.Iic c := by
    ext σ; simp
  rw [h2, h1]
  have h3 : ∀ v : V, iidLaw V ν ((fun σ : V → ℝ => σ v) ⁻¹' Set.Iic c) = ν {s | s ≤ c} := by
    intro v
    have := (measurePreserving_eval_infinitePi (fun _ : V => ν) v).measure_preimage
      (measurableSet_Iic (a := c)).nullMeasurableSet
    exact this
  simp only [h3, Finset.prod_const]

/-! ### The expected odometers `m_n(x) = E U_n^σ(x)` -/

/-- `m_n(x) = E U_n^σ(x)` (book line 1116). -/
noncomputable def mOd (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (x : V) : ℝ :=
  ∫ σ, G.parallelOdometer σ n x ∂(iidLaw V ν)

section Expected

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

omit [DecidableEq V] in
theorem ae_all_coord_bound [Countable V] {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) :
    ∀ᵐ σ ∂(iidLaw V ν), ∀ v, |σ v| ≤ C :=
  ae_all_iff.2 fun v => coord_ae_bound ν hC v

omit [DecidableEq V] in
theorem nonneg_of_ae_abs_le {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) : 0 ≤ C := by
  obtain ⟨s, hs⟩ := hC.exists
  exact (abs_nonneg s).trans hs

omit [DecidableEq V] in
/-- `U_n ≤ (C + 1) n` almost surely and `U_n ≥ 0`, hence `m_n ≤ C₀ n` (book line 1116, with `C₀ = C + 1`). -/
theorem ae_odometer_le (hdeg : ∀ x, 1 ≤ G.deg x) [Countable V] {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) (n : ℕ) (x : V) :
    ∀ᵐ σ ∂(iidLaw V ν), 0 ≤ G.parallelOdometer σ n x ∧ G.parallelOdometer σ n x ≤ (C + 1) * n := by
  have hC0 := nonneg_of_ae_abs_le ν hC
  filter_upwards [ae_all_coord_bound ν hC] with σ hσ
  refine ⟨G.parallelOdometer_nonneg σ n x, odometer_le_linear G hdeg σ (by linarith) (fun v => ?_) n x⟩
  have hv : σ v - 1 ≤ C + 1 := by linarith [(abs_le.1 (hσ v)).2]
  have hd : (1 : ℝ) ≤ G.deg v := by exact_mod_cast hdeg v
  rcases le_total 0 (σ v - 1) with h | h
  · exact (div_le_self h hd).trans hv
  · exact (div_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (by linarith)

omit [DecidableEq V] in
theorem odometer_integrable (hdeg : ∀ x, 1 ≤ G.deg x) [Countable V] {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) (n : ℕ) (x : V) :
    Integrable (fun σ => G.parallelOdometer σ n x) (iidLaw V ν) :=
  Integrable.of_bound (C := (C + 1) * n) (G.measurable_parallelOdometer n x).aestronglyMeasurable
    ((ae_odometer_le G ν hdeg hC n x).mono fun σ h => by
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)

omit [DecidableEq V] in
theorem mOd_nonneg (n : ℕ) (x : V) : 0 ≤ mOd G ν n x :=
  integral_nonneg fun σ => G.parallelOdometer_nonneg σ n x

omit [DecidableEq V] in
/-- `n ↦ m_n(x)` is nondecreasing (book lines 1117-1118: "the odometers `U_n^σ` increase in `n`"). -/
theorem mOd_mono (hdeg : ∀ x, 1 ≤ G.deg x) [Countable V] {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) (x : V) :
    Monotone fun n => mOd G ν n x :=
  monotone_nat_of_le_succ fun n => integral_mono (odometer_integrable G ν hdeg hC n x)
    (odometer_integrable G ν hdeg hC (n + 1) x) fun σ => G.parallelOdometer_mono σ (Nat.le_succ n) x

/-- `Fact 1` of Step 1 (book lines 1129-1134): conditioning on the event `A_x` that all masses at distance `< N` from `x` are at most `c`
does not increase the expected odometer, `E[U_n(y); A_x] ≤ P(A_x) m_n(y)`. It is proved below (`condOdometerBound`) by the book's
quantile coupling, not by a Harris inequality. -/
def CondOdometerBound : Prop :=
  ∀ (n N : ℕ) (x y : V) (c : ℝ),
    ∫ σ in {σ : V → ℝ | ∀ v ∈ Sset G N x, σ v ≤ c}, G.parallelOdometer σ n y ∂(iidLaw V ν) ≤
      (iidLaw V ν).real {σ : V → ℝ | ∀ v ∈ Sset G N x, σ v ≤ c} * mOd G ν n y

omit [DecidableEq V] in
theorem measurableSet_masses_le (S : Finset V) (c : ℝ) : MeasurableSet {σ : V → ℝ | ∀ v ∈ S, σ v ≤ c} := by
  have : {σ : V → ℝ | ∀ v ∈ S, σ v ≤ c} = ⋂ v ∈ S, (fun σ : V → ℝ => σ v) ⁻¹' Set.Iic c := by
    ext σ; simp
  rw [this]
  exact Finset.measurableSet_biInter S fun v _ => measurable_pi_apply v measurableSet_Iic

/-- `Fact 1` (book lines 1129-1134): "conditioning on `A_x` lowers the masses in the ball in the stochastic order and leaves the other masses
unchanged" (`QuantileCoupling.restrict_infinitePi_eq`, `cdf_le_cdf_condLaw`); "`U_n` is nondecreasing in the initial masses"
(`odometer_mono_sigma`); "coupling the conditional and unconditional laws through their quantile functions" (`integral_infinitePi_le`)
"gives `E[U_n(y) | A_x] ≤ m_n(y)`". -/
theorem condOdometerBound (hdeg : ∀ x, 1 ≤ G.deg x) [Countable V] {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) :
    CondOdometerBound G ν := by
  intro n N x y c
  set S := Sset G N x with hS
  set A := {σ : V → ℝ | ∀ v ∈ S, σ v ≤ c} with hA
  have hfi : Integrable (fun σ => G.parallelOdometer σ n y) (iidLaw V ν) := odometer_integrable G ν hdeg hC n y
  have hPA : iidLaw V ν A = ν (Set.Iic c) ^ S.card := measure_masses_le ν S c
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · have hAu : A = Set.univ := by ext σ; simp [hA, hSe]
    rw [hAu, Measure.restrict_univ, probReal_univ, one_mul]
    exact le_of_eq rfl
  by_cases hp : ν (Set.Iic c) = 0
  · have h0 : iidLaw V ν A = 0 := by rw [hPA, hp]; exact zero_pow (Finset.card_ne_zero.2 hSne)
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, measureReal_def, h0]
    simp
  have hpt : ν (Set.Iic c) ≠ ⊤ := measure_ne_top ν _
  have hpk : ν (Set.Iic c) ^ S.card ≠ 0 := pow_ne_zero _ hp
  have hpkt : ν (Set.Iic c) ^ S.card ≠ ⊤ := ENNReal.pow_ne_top hpt
  have hres := QuantileCoupling.restrict_infinitePi_eq (ν := ν) (S := S) (c := c) hp
  haveI : ∀ v : V, IsProbabilityMeasure (QuantileCoupling.condLaw ν S c v) := QuantileCoupling.isProbabilityMeasure_condLaw hp
  have hQ : Integrable (fun σ => G.parallelOdometer σ n y) (Measure.infinitePi (QuantileCoupling.condLaw ν S c)) := by
    have h1 : Integrable (fun σ => G.parallelOdometer σ n y) ((iidLaw V ν).restrict A) := hfi.restrict
    have h2 : Integrable (fun σ => G.parallelOdometer σ n y) (ν (Set.Iic c) ^ S.card • Measure.infinitePi (QuantileCoupling.condLaw ν S c)) := by
      rw [← hres]; exact h1
    exact (integrable_smul_measure hpk hpkt).1 h2
  have hle : ∫ σ, G.parallelOdometer σ n y ∂(Measure.infinitePi (QuantileCoupling.condLaw ν S c)) ≤
      ∫ σ, G.parallelOdometer σ n y ∂(iidLaw V ν) :=
    QuantileCoupling.integral_infinitePi_le (QuantileCoupling.condLaw ν S c) (fun _ => ν)
      (fun v s => QuantileCoupling.cdf_le_cdf_condLaw hp v s) (G.measurable_parallelOdometer n y)
      (fun σ σ' h => odometer_mono_sigma G hdeg h n y) hQ hfi
  have hint : ∫ σ in A, G.parallelOdometer σ n y ∂(iidLaw V ν) =
      (ν (Set.Iic c) ^ S.card).toReal * ∫ σ, G.parallelOdometer σ n y ∂(Measure.infinitePi (QuantileCoupling.condLaw ν S c)) := by
    show ∫ σ, G.parallelOdometer σ n y ∂((iidLaw V ν).restrict A) = _
    rw [show (iidLaw V ν).restrict A = _ from hres, integral_smul_measure, smul_eq_mul]
  rw [hint, measureReal_def, hPA]
  exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg

theorem integrable_Zn {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) (N : ℕ) (x : V) :
    Integrable (fun σ => Zn G N x σ) (iidLaw V ν) := by
  unfold Zn
  exact integrable_finsetSum _ fun v _ =>
    (((coord_memLp ν hC v).integrable one_le_two).sub (integrable_const 1)).const_mul _

/-- `E Z_N(x) = (μ - 1) ∑_v 𝒢_{<N}(x, v) = 0` when `μ = 1` (book line 1137, "`E Z_N(x) = 0`"). -/
theorem integral_Zn {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) (hμ : ∫ s, s ∂ν = 1) (N : ℕ) (x : V) :
    ∫ σ, Zn G N x σ ∂(iidLaw V ν) = 0 := by
  have hi : ∀ v, Integrable (fun σ : V → ℝ => hh G N x v * (σ v - 1)) (iidLaw V ν) := fun v => by
    exact (((coord_memLp ν hC v).integrable one_le_two).sub (integrable_const 1)).const_mul _
  unfold Zn
  rw [integral_finsetSum _ fun v _ => hi v]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [integral_const_mul, integral_sub ((coord_memLp ν hC v).integrable one_le_two) (integrable_const 1),
    coord_integral, hμ]
  simp

/-- The one-step inequality of Step 1 (book lines 1152-1164):
`m_{n+N}(x) ≥ L + P(A_x) (ε N / deg_max - L)` whenever `L ≤ m_n(y)` for all `y`. -/
theorem one_step (hdeg : ∀ x, 0 < G.deg x) [Countable V] {D : ℕ} (hD : ∀ v, G.deg v ≤ D) {C : ℝ}
    (hC : ∀ᵐ s ∂ν, |s| ≤ C) (hμ : ∫ s, s ∂ν = 1) (hH : CondOdometerBound G ν) {ε : ℝ} (hε : 0 ≤ ε) (n N : ℕ) (x : V)
    {L : ℝ} (hL : ∀ y, L ≤ mOd G ν n y) :
    L + (iidLaw V ν).real {σ : V → ℝ | ∀ v ∈ Sset G N x, σ v ≤ 1 - ε} * (ε * N / D - L) ≤ mOd G ν (n + N) x := by
  have hdeg1 : ∀ x, 1 ≤ G.deg x := hdeg
  set P := iidLaw V ν with hP
  set A : Set (V → ℝ) := {σ | ∀ v ∈ Sset G N x, σ v ≤ 1 - ε} with hA
  have hAm : MeasurableSet A := measurableSet_masses_le _ _
  set pA : ℝ := P.real A with hpA
  have hpA0 : 0 ≤ pA := measureReal_nonneg
  have hpA1 : pA ≤ 1 := measureReal_le_one
  have hUi : ∀ n y, Integrable (fun σ => G.parallelOdometer σ n y) P := fun n y => odometer_integrable G ν hdeg1 hC n y
  -- weights
  set R := Rset G N x with hR
  set w : V → ℝ := fun y => (pj G N x y).toReal with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => ENNReal.toReal_nonneg
  have hw1 : ∑ y ∈ R, w y = 1 := sum_weights G hdeg N x
  -- the pointwise lower bound
  have hpt : ∀ σ, Zn G N x σ + ∑ y ∈ R, w y * G.parallelOdometer σ n y ≤ G.parallelOdometer σ (n + N) x :=
    fun σ => odometer_add_ge G hdeg σ n N x
  have hint1 : Integrable (fun σ => Zn G N x σ + ∑ y ∈ R, w y * G.parallelOdometer σ n y) P :=
    (integrable_Zn G ν hC N x).add (integrable_finsetSum _ fun y _ => (hUi n y).const_mul _)
  -- `∫_{Aᶜ} U_{n+N}(x) ≤ m_{n+N}(x)`
  have h1 : ∫ σ in Aᶜ, G.parallelOdometer σ (n + N) x ∂P ≤ mOd G ν (n + N) x :=
    setIntegral_le_integral (hUi _ _) (ae_of_all _ fun σ => G.parallelOdometer_nonneg σ _ x)
  have h2 : ∫ σ in Aᶜ, (Zn G N x σ + ∑ y ∈ R, w y * G.parallelOdometer σ n y) ∂P ≤
      ∫ σ in Aᶜ, G.parallelOdometer σ (n + N) x ∂P :=
    setIntegral_mono hint1.integrableOn (hUi _ _).integrableOn hpt
  have h3 : ∫ σ in Aᶜ, (Zn G N x σ + ∑ y ∈ R, w y * G.parallelOdometer σ n y) ∂P =
      ∫ σ in Aᶜ, Zn G N x σ ∂P + ∑ y ∈ R, w y * ∫ σ in Aᶜ, G.parallelOdometer σ n y ∂P := by
    rw [integral_add (integrable_Zn G ν hC N x).integrableOn
      (integrable_finsetSum _ fun y _ => (hUi n y).const_mul _).integrableOn,
      integral_finsetSum _ fun y _ => ((hUi n y).const_mul _).integrableOn]
    simp only [integral_const_mul]
    rfl
  -- the `Z` term
  have h4 : (ε * N / D) * pA ≤ ∫ σ in Aᶜ, Zn G N x σ ∂P := by
    have hsplit := integral_add_compl hAm (integrable_Zn G ν hC N x)
    rw [integral_Zn G ν hC hμ] at hsplit
    have hle : ∫ σ in A, Zn G N x σ ∂P ≤ ∫ σ in A, -(ε * N / D) ∂P :=
      setIntegral_mono_on (integrable_Zn G ν hC N x).integrableOn (integrable_const _).integrableOn hAm
        fun σ hσ => Zn_le_of_masses_le G hdeg hD N x hε hσ
    rw [setIntegral_const, smul_eq_mul] at hle
    nlinarith
  -- the `U_n` terms
  have h5 : ∀ y, (1 - pA) * L ≤ ∫ σ in Aᶜ, G.parallelOdometer σ n y ∂P := by
    intro y
    have hsplit := integral_add_compl hAm (hUi n y)
    have hh := hH n N x y (1 - ε)
    have hmy : mOd G ν n y = ∫ σ, G.parallelOdometer σ n y ∂P := rfl
    have hLy := hL y
    nlinarith [mul_nonneg (sub_nonneg.2 hpA1) (sub_nonneg.2 hLy)]
  have h6 : (1 - pA) * L ≤ ∑ y ∈ R, w y * ∫ σ in Aᶜ, G.parallelOdometer σ n y ∂P := by
    calc (1 - pA) * L = ∑ y ∈ R, w y * ((1 - pA) * L) := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h5 y) (hw0 y)
  nlinarith

/-- Step 1 of part (b) of `t.divsand-bounded-degree` (book lines 1122-1168): if `μ = 1` and the masses are not almost surely constant, the expected
odometers `m_n(x) = E U_n^σ(x)` tend to infinity, for every `x`. Fact 1 (`condOdometerBound`, book lines 1129-1134) is proved by quantile coupling. -/
theorem expected_odometer_tendsto (hc : G.IsStronglyConnected) [Infinite V] {D : ℕ} (hD : ∀ v, G.deg v ≤ D) {C : ℝ}
    (hC : ∀ᵐ s ∂ν, |s| ≤ C) (hμ : ∫ s, s ∂ν = 1) (hnc : ¬ ∃ c : ℝ, ∀ᵐ s ∂ν, s = c) (x : V) :
    Filter.Tendsto (fun n => mOd G ν n x) Filter.atTop Filter.atTop := by
  haveI : Nontrivial V := inferInstance
  haveI := G.countable_of_isStronglyConnected hc
  have hdeg : ∀ x, 0 < G.deg x := fun x => one_le_deg_of_isStronglyConnected G hc x
  have hH : CondOdometerBound G ν := condOdometerBound G ν hdeg hC
  have hD1 : 1 ≤ D := (hdeg x).trans_le (hD x)
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  obtain ⟨ε, hε, hpε⟩ := exists_eps ν hC hμ hnc
  set pε : ℝ := (ν {s | s ≤ 1 - ε}).toReal with hpεdef
  have hpε0 : 0 < pε := ENNReal.toReal_pos hpε.ne' (measure_ne_top _ _)
  have hpε1 : pε ≤ 1 := by
    rw [hpεdef]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hmn : ∀ n y, 0 ≤ mOd G ν n y := fun n y => mOd_nonneg G ν n y
  set a : ℕ → ℝ := fun n => ⨅ y, mOd G ν n y with ha
  have hbdd : ∀ n, BddBelow (Set.range fun y => mOd G ν n y) := fun n => ⟨0, by rintro _ ⟨y, rfl⟩; exact hmn n y⟩
  have ha0 : ∀ n, 0 ≤ a n := fun n => le_ciInf fun y => hmn n y
  have hale : ∀ n y, a n ≤ mOd G ν n y := fun n y => ciInf_le (hbdd n) y
  have hunb : ∀ M : ℝ, ∃ n, M ≤ a n := by
    by_contra hcon
    push Not at hcon
    obtain ⟨M, hM⟩ := hcon
    -- the book: `a_n` increases; suppose it converges to a finite limit `a`
    have hmono : Monotone a := fun n n' hnn' => le_ciInf fun y =>
      (hale n y).trans (mOd_mono G ν (fun x => hdeg x) hC y hnn')
    have hbddA : BddAbove (Set.range a) := ⟨M, by rintro _ ⟨n, rfl⟩; exact (hM n).le⟩
    have hlim : Filter.Tendsto a Filter.atTop (nhds (⨆ n, a n)) := tendsto_atTop_ciSup hmono hbddA
    set A : ℝ := ⨆ n, a n with hA
    have hanA : ∀ n, a n ≤ A := fun n => le_ciSup hbddA n
    have hA0 : 0 ≤ A := (ha0 0).trans (hanA 0)
    -- choose `N` with `t = ε N / D > a`
    obtain ⟨N, hN⟩ := exists_nat_gt (A * D / ε)
    set t : ℝ := ε * N / D with ht
    have htA : A < t := by
      rw [ht, lt_div_iff₀ (by linarith)]
      rw [div_lt_iff₀ hε] at hN
      linarith
    set q : ℝ := pε ^ (N * D ^ N) with hq
    have hq0 : 0 < q := pow_pos hpε0 _
    -- `a_{n+N} ≥ a_n + q (t - a_n)`
    have hstep : ∀ n, a n + q * (t - a n) ≤ a (n + N) := by
      intro n
      refine le_ciInf fun y => ?_
      have h1 := one_step G ν hdeg hD hC hμ hH hε.le n N y (L := a n) (hale n)
      have hpA : q ≤ (iidLaw V ν).real {σ : V → ℝ | ∀ v ∈ Sset G N y, σ v ≤ 1 - ε} := by
        rw [Measure.real, measure_masses_le, ENNReal.toReal_pow]
        exact pow_le_pow_of_le_one hpε0.le hpε1 (card_Sset_le G hD1 hD N y)
      have h2 : q * (t - a n) ≤ (iidLaw V ν).real {σ : V → ℝ | ∀ v ∈ Sset G N y, σ v ≤ 1 - ε} * (ε * N / D - a n) :=
        mul_le_mul hpA (le_of_eq (by rw [ht])) (by linarith [hanA n]) measureReal_nonneg
      linarith
    -- letting `n → ∞` gives `a ≥ a + q (t - a) > a`
    have hl1 : Filter.Tendsto (fun n => a n + q * (t - a n)) Filter.atTop (nhds (A + q * (t - A))) :=
      hlim.add ((tendsto_const_nhds.sub hlim).const_mul q)
    have hl2 : Filter.Tendsto (fun n => a (n + N)) Filter.atTop (nhds A) :=
      hlim.comp (Filter.tendsto_add_atTop_nat N)
    have hge : A + q * (t - A) ≤ A := le_of_tendsto_of_tendsto' hl1 hl2 hstep
    have := mul_pos hq0 (sub_pos.2 htA)
    linarith
  refine Filter.tendsto_atTop.2 fun M => Filter.eventually_atTop.2 ?_
  obtain ⟨n0, hn0⟩ := hunb M
  exact ⟨n0, fun n hn => hn0.trans ((hale n0 x).trans (mOd_mono G ν (fun x => hdeg x) hC x hn))⟩

end Expected

end LaplacianGrowth.BoundedDegreeB
