import LaplacianGrowth.Rotor.DirectedRecurrence
import LaplacianGrowth.Rotor.QuantRecurrence
import Mathlib.Analysis.PSeries
import Mathlib.Data.Real.ENatENNReal

/-!
# Uniform rotor walk on the `F`-lattice returns late: the first return time has infinite expectation (exercise `x.f-lattice-no-return`)

`chapter-rotor-basic.tex`, lines 2505-2518; solution `chapter-solutions.tex`, lines 5278-5319 ("S"). All line numbers
are lines of the book at the pin `65beea4`.

Uniform rotor walk started at `0` on the `F`-lattice: `fLattice.digraph.rotorWalk ρ 0` with `ρ` distributed according to
`uniformRotorLaw`; `u_t(0)` is `rotorOdometer ρ 0 t 0`. The lemmas below take the bound `ℙ{u_t(0) = 1} ≥ 1/(2t-1)`
(S 5279-5311) as a hypothesis (`NoReturnBound`) and derive that the first return time `T` to `0` has infinite
expectation, by the printed steps of S 5312-5315:

* S 5312-5313, "On the event `{u_t(0) = 1}` the walk does not return to `0` at the times `1, …, t-1`":
  `odometer_eq_one_iff`;
* S 5313-5314, "so the first return time `T` to `0` satisfies `ℙ{T ≥ t} ≥ 1/(2t-1)` for every integer `t ≥ 2`":
  `le_returnTime_of_odometer_eq_one` (the inclusion `{u_t(0) = 1} ⊆ {T ≥ t}`) and `measure_le_returnTime_ge`;
* S 5315, "`𝔼 T = ∑_{t ≥ 1} ℙ{T ≥ t}`": `lintegral_returnTime_eq_tsum`. FILL: the pointwise identity
  `T = ∑_{t ≥ 1} 𝟙{T ≥ t}` (`tsum_indicator_Ici_eq`) and the measurability of `{T ≥ t}` (`le_returnTime_iff`,
  `measurableSet_le_returnTime`);
* S 5315, "`= ∞`": `lintegral_returnTime_eq_top`. FILL: the divergence of `∑ 1/(2t-1)`, by comparison with the
  harmonic series (`third_harmonic_le`).

The last sentence of the solution (S 5315-5318, the inequality of `t.quant-recurrence` fails) is in
`Rotor/ExercisesFLatticeQuant.lean`.
-/

open MeasureTheory Filter

namespace LaplacianGrowth.ExercisesFLattice

open Digraph

/-- The rotor configurations of the `F`-lattice. -/
abbrev FConfig := DirectedLattice.fLattice.digraph.RotorConfig (∅ : Set (Fin 2 → ℤ))

/-- The event `{u_t(0) = 1}`: the walk leaves `0` exactly once before time `t`. -/
def noReturn (t : ℕ) : Set FConfig := {ρ | DirectedLattice.fLattice.digraph.rotorOdometer ρ 0 t 0 = 1}

/-- The bound of the exercise, S 5279-5311 (display 5308-5311): `ℙ{u_t(0) = 1} ≥ 1/(2t-1)` for every integer `t ≥ 2`. -/
def NoReturnBound : Prop :=
  ∀ t : ℕ, 2 ≤ t → ENNReal.ofReal (1 / (2 * (t : ℝ) - 1)) ≤ DirectedLattice.fLattice.digraph.uniformRotorLaw (noReturn t)

open Classical in
/-- The first return time `min {t ≥ 1 : X_t = 0}` to the origin, `⊤` if the walk never returns. -/
noncomputable def returnTime (ρ : FConfig) : ℕ∞ :=
  if h : ∃ t : ℕ, 1 ≤ t ∧ DirectedLattice.fLattice.digraph.rotorWalk ρ 0 t = 0 then ((Nat.find h : ℕ) : ℕ∞) else ⊤

/-! ### The first return time has infinite expectation (S 5312-5315) -/

/-- S 5312-5313: "On the event `{u_t(0) = 1}` the walk does not return to `0` at the times `1, …, t-1`". The walk
starts at `0`, so `u_t(0) = 1` leaves no other visit to `0` before time `t`. -/
theorem odometer_eq_one_iff {ρ : FConfig} {t : ℕ} (h : ρ ∈ noReturn t) :
    ∀ r, 1 ≤ r → r < t → DirectedLattice.fLattice.digraph.rotorWalk ρ 0 r ≠ 0 := by
  intro r hr1 hrt hr0
  have hcount : DirectedLattice.fLattice.digraph.rotorOdometer ρ 0 t 0 = 1 := h
  unfold rotorOdometer at hcount
  rw [Nat.count_eq_card_filter_range] at hcount
  have hsub : ({0, r} : Finset ℕ) ⊆
      (Finset.range t).filter fun s => DirectedLattice.fLattice.digraph.rotorWalk ρ 0 s = 0 := by
    intro s hs
    rw [Finset.mem_insert, Finset.mem_singleton] at hs
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hs with rfl | rfl
    · exact ⟨by omega, rfl⟩
    · exact ⟨hrt, hr0⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair (by omega)] at h2
  omega

/-- FILL (the meaning of `T ≥ t`): the first return time is at least `t` if and only if the walk is not at `0` at the
times `1, …, t-1`. -/
theorem le_returnTime_iff (ρ : FConfig) (t : ℕ) :
    (t : ℕ∞) ≤ returnTime ρ ↔ ∀ r, 1 ≤ r → r < t → DirectedLattice.fLattice.digraph.rotorWalk ρ 0 r ≠ 0 := by
  classical
  unfold returnTime
  split_ifs with hex
  · rw [Nat.cast_le, Nat.le_find_iff]
    exact ⟨fun h r hr1 hrt hr0 => h r hrt ⟨hr1, hr0⟩, fun h r hrt hr => h r hr.1 hrt hr.2⟩
  · exact ⟨fun _ r hr1 _ hr0 => hex ⟨r, hr1, hr0⟩, fun _ => le_top⟩

/-- S 5313: on `{u_t(0) = 1}` the first return time is at least `t`, that is, `{u_t(0) = 1} ⊆ {T ≥ t}`. -/
theorem le_returnTime_of_odometer_eq_one {ρ : FConfig} {t : ℕ} (h : ρ ∈ noReturn t) :
    (t : ℕ∞) ≤ returnTime ρ :=
  (le_returnTime_iff ρ t).2 (odometer_eq_one_iff h)

/-- S 5313-5314: "so the first return time `T` to `0` satisfies `ℙ{T ≥ t} ≥ 1/(2t-1)` for every integer `t ≥ 2`". -/
theorem measure_le_returnTime_ge (hb : NoReturnBound) (t : ℕ) (ht : 2 ≤ t) :
    ENNReal.ofReal (1 / (2 * (t : ℝ) - 1)) ≤
      DirectedLattice.fLattice.digraph.uniformRotorLaw {ρ | (t : ℕ∞) ≤ returnTime ρ} :=
  (hb t ht).trans (measure_mono fun _ h => le_returnTime_of_odometer_eq_one h)

/-- FILL (measurability of `{T ≥ t}`): by `le_returnTime_iff` the event is the preimage, under the measurable map
`ρ ↦ (X_n)` (library `measurable_rotorPath`), of the set of paths that avoid `0` at the times `1, …, t-1`. -/
theorem measurableSet_le_returnTime (t : ℕ) : MeasurableSet {ρ : FConfig | (t : ℕ∞) ≤ returnTime ρ} := by
  have hpath : MeasurableSet {x : ℕ → Fin 2 → ℤ | ∀ r, 1 ≤ r → r < t → x r ≠ 0} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      ((measurable_pi_apply (X := fun _ : ℕ => Fin 2 → ℤ) r) (measurableSet_singleton 0)).compl
  have h : {ρ : FConfig | (t : ℕ∞) ≤ returnTime ρ} =
      (fun ρ : FConfig => fun n => DirectedLattice.fLattice.digraph.rotorWalk ρ 0 n) ⁻¹'
        {x : ℕ → Fin 2 → ℤ | ∀ r, 1 ≤ r → r < t → x r ≠ 0} := Set.ext fun ρ => le_returnTime_iff ρ t
  rw [h]
  exact measurable_rotorPath DirectedLattice.fLattice hpath

/-- FILL (the pointwise form of the tail-sum formula): `n = ∑_{t ≥ 1} 𝟙{n ≥ t}` for `n` a natural number or `∞`. -/
theorem tsum_indicator_Ici_eq (n : ℕ∞) :
    ∑' t : ℕ, (Set.Ici (((t + 1 : ℕ) : ℕ∞))).indicator (fun _ => (1 : ENNReal)) n = (n : ENNReal) := by
  rcases eq_or_ne n ⊤ with rfl | hn
  · have h1 : ∀ t : ℕ, (Set.Ici (((t + 1 : ℕ) : ℕ∞))).indicator (fun _ => (1 : ENNReal)) ⊤ = 1 := fun t =>
      Set.indicator_of_mem (Set.mem_Ici.2 le_top) _
    simp only [h1]
    rw [ENat.toENNReal_top]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 hn
    have h1 : ∀ t ∈ Finset.range m,
        (Set.Ici (((t + 1 : ℕ) : ℕ∞))).indicator (fun _ => (1 : ENNReal)) (m : ℕ∞) = 1 := fun t ht =>
      Set.indicator_of_mem (Set.mem_Ici.2 (Nat.cast_le.2 (Nat.succ_le_of_lt (Finset.mem_range.1 ht)))) _
    have h0 : ∀ t ∉ Finset.range m,
        (Set.Ici (((t + 1 : ℕ) : ℕ∞))).indicator (fun _ => (1 : ENNReal)) (m : ℕ∞) = 0 := fun t ht =>
      Set.indicator_of_notMem (fun hmem => ht (Finset.mem_range.2 (Nat.cast_le.1 (Set.mem_Ici.1 hmem)))) _
    rw [tsum_eq_sum h0, Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_one,
      ENat.toENNReal_coe]

/-- S 5315: "`𝔼 T = ∑_{t ≥ 1} ℙ{T ≥ t}`" (the sum is indexed by `t - 1 ∈ ℕ`). Integrate the pointwise identity
`T = ∑_{t ≥ 1} 𝟙{T ≥ t}` term by term (FILL: `tsum_indicator_Ici_eq`, `measurableSet_le_returnTime`). -/
theorem lintegral_returnTime_eq_tsum :
    ∫⁻ ρ, (returnTime ρ : ENNReal) ∂DirectedLattice.fLattice.digraph.uniformRotorLaw =
      ∑' t : ℕ, DirectedLattice.fLattice.digraph.uniformRotorLaw {ρ | ((t + 1 : ℕ) : ℕ∞) ≤ returnTime ρ} := by
  have h1 : ∀ ρ : FConfig, (returnTime ρ : ENNReal) =
      ∑' t : ℕ, ({ρ : FConfig | ((t + 1 : ℕ) : ℕ∞) ≤ returnTime ρ}).indicator (fun _ => (1 : ENNReal)) ρ :=
    fun ρ => (tsum_indicator_Ici_eq (returnTime ρ)).symm
  rw [lintegral_congr h1, lintegral_tsum fun t =>
    (measurable_const.indicator (measurableSet_le_returnTime (t + 1))).aemeasurable]
  refine tsum_congr fun t => ?_
  rw [lintegral_indicator_const (measurableSet_le_returnTime (t + 1)), one_mul]

/-- FILL (divergence of `∑ 1/(2t-1)`, comparison with the harmonic series):
`(1/3) ∑_{i<n} 1/(i+1) ≤ ∑_{i<n} 1/(2(i+2)-1)`: termwise, `2(i+2) - 1 = 2i + 3 ≤ 3(i+1)`. -/
theorem third_harmonic_le (n : ℕ) :
    (1 / 3) * ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)) ≤
      ∑ i ∈ Finset.range n, 1 / (2 * (((i + 2 : ℕ) : ℝ)) - 1) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  push_cast
  rw [div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- FILL (divergence of `∑ 1/(2t-1)`): under the tail bounds `ℙ{T ≥ t} ≥ 1/(2t-1)` for `t ≥ 2`, the partial sums of
`∑_{t ≥ 1} ℙ{T ≥ t}` dominate one third of the partial sums of the harmonic series:
`(1/3) ∑_{i<n} 1/(i+1) ≤ ∑_{t=2}^{n+1} 1/(2t-1) ≤ ∑_{t=2}^{n+1} ℙ{T ≥ t} ≤ ∑_{t ≥ 1} ℙ{T ≥ t}`. -/
theorem third_harmonic_le_tsum_measure (hb : NoReturnBound) (n : ℕ) :
    ENNReal.ofReal ((1 / 3) * ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1))) ≤
      ∑' t : ℕ, DirectedLattice.fLattice.digraph.uniformRotorLaw {ρ | ((t + 1 : ℕ) : ℕ∞) ≤ returnTime ρ} := by
  calc ENNReal.ofReal ((1 / 3) * ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)))
      ≤ ENNReal.ofReal (∑ i ∈ Finset.range n, 1 / (2 * (((i + 2 : ℕ) : ℝ)) - 1)) :=
        ENNReal.ofReal_le_ofReal (third_harmonic_le n)
    _ = ∑ i ∈ Finset.range n, ENNReal.ofReal (1 / (2 * (((i + 2 : ℕ) : ℝ)) - 1)) := by
        refine ENNReal.ofReal_sum_of_nonneg fun i _ => ?_
        have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        push_cast
        exact div_nonneg zero_le_one (by linarith)
    _ ≤ ∑ i ∈ Finset.range n, DirectedLattice.fLattice.digraph.uniformRotorLaw
          {ρ | (((i + 1) + 1 : ℕ) : ℕ∞) ≤ returnTime ρ} :=
        Finset.sum_le_sum fun i _ => measure_le_returnTime_ge hb (i + 2) (by omega)
    _ ≤ ∑' i : ℕ, DirectedLattice.fLattice.digraph.uniformRotorLaw
          {ρ | (((i + 1) + 1 : ℕ) : ℕ∞) ≤ returnTime ρ} := ENNReal.sum_le_tsum _
    _ ≤ ∑' t : ℕ, DirectedLattice.fLattice.digraph.uniformRotorLaw {ρ | ((t + 1 : ℕ) : ℕ∞) ≤ returnTime ρ} :=
        ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : ℕ => i + 1) (fun _ _ h => Nat.succ_injective h)
          fun t => DirectedLattice.fLattice.digraph.uniformRotorLaw {ρ | ((t + 1 : ℕ) : ℕ∞) ≤ returnTime ρ}

/-- S 5315: "and `𝔼 T = ∑_{t ≥ 1} ℙ{T ≥ t} = ∞`". The identity is `lintegral_returnTime_eq_tsum`; the sum is infinite
because `ℙ{T ≥ t} ≥ 1/(2t-1)` for `t ≥ 2` (`measure_le_returnTime_ge`, S 5313-5314) and `∑ 1/(2t-1)` diverges (FILL:
`third_harmonic_le_tsum_measure`, the harmonic series). -/
theorem lintegral_returnTime_eq_top (hb : NoReturnBound) :
    ∫⁻ ρ, (returnTime ρ : ENNReal) ∂DirectedLattice.fLattice.digraph.uniformRotorLaw = ⊤ := by
  rw [lintegral_returnTime_eq_tsum]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨n, hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop (3 * (r : ℝ))).exists
  refine le_trans ?_ (third_harmonic_le_tsum_measure hb n)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end LaplacianGrowth.ExercisesFLattice
