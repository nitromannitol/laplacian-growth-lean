import LaplacianGrowth.Rotor.SquareLattice
import LaplacianGrowth.Rotor.DirectedLattice
import LaplacianGrowth.Percolation.SmallAnnuli
import LaplacianGrowth.Rotor.SquareTrap
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli

/-!
# The laws of the bits and of the rotors on the square lattice

Moved unchanged from `LaplacianGrowth.Rotor.SquareCycles`, which imports this file. Sections: Part A: the finite lemma,
replacing the law of a pair of bits one site at a time; Part B: the three laws of a pair of bits, and the finite
reduction; Part C: finite unions and countable unions of cylinders; Part D: the laws of the three bit configurations;
Part E: the rotor law as a function of two fair bits per vertex.
-/

open MeasureTheory ProbabilityTheory Filter

namespace LaplacianGrowth.SquareCycles

/-! ### Part A: the finite lemma, replacing the law of a pair of bits one site at a time -/

section Finite

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The state of the two bits of a pair: the bit on side `s` is `y s`. -/
abbrev St : Type := Bool → Bool

/-- Both bits `0`. -/
def c00 : St := fun _ => false
/-- Both bits `1`. -/
def c11 : St := fun _ => true
/-- Bit `0` on side `false`, bit `1` on side `true`. -/
def c01 : St := fun s => s
/-- Bit `1` on side `false`, bit `0` on side `true`. -/
def c10 : St := fun s => !s

/-- Law of two identical fair bits. -/
noncomputable def wId (y : St) : ℝ := if y false = y true then 1 / 2 else 0
/-- Law of two independent fair bits. -/
noncomputable def wInd (_ : St) : ℝ := 1 / 4
/-- Law of two complementary fair bits. -/
noncomputable def wComp (y : St) : ℝ := if y false = y true then 0 else 1 / 2

theorem sum_St (f : St → ℝ) : ∑ y, f y = f c00 + f c01 + f c10 + f c11 := by
  rw [Fintype.sum_equiv (Equiv.boolArrowEquivProd Bool) f
    (fun q => f ((Equiv.boolArrowEquivProd Bool).symm q)) (by
      intro x; congr 1; funext s; cases s <;> simp [Equiv.boolArrowEquivProd])]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have h00 : (Equiv.boolArrowEquivProd Bool).symm (false, false) = c00 := by
    funext s; cases s <;> simp [Equiv.boolArrowEquivProd, c00]
  have h01 : (Equiv.boolArrowEquivProd Bool).symm (false, true) = c01 := by
    funext s; cases s <;> simp [Equiv.boolArrowEquivProd, c01]
  have h10 : (Equiv.boolArrowEquivProd Bool).symm (true, false) = c10 := by
    funext s; cases s <;> simp [Equiv.boolArrowEquivProd, c10]
  have h11 : (Equiv.boolArrowEquivProd Bool).symm (true, true) = c11 := by
    funext s; cases s <;> simp [Equiv.boolArrowEquivProd, c11]
  rw [h00, h01, h10, h11]; ring

open Classical in
/-- The probability of the event `B` when the pair at `q` has law `w q`, the pairs independent. -/
noncomputable def pr (w : P → St → ℝ) (B : (P → St) → Prop) : ℝ :=
  ∑ κ : P → St, (∏ p, w p (κ p)) * (if B κ then 1 else 0)

open Classical in
/-- The conditional probability weight of the pair at `p` being in the state `y`, given the others. -/
noncomputable def Gp (w : P → St → ℝ) (p : P) (B : (P → St) → Prop) (y : St) : ℝ :=
  ∑ κ ∈ Finset.univ.filter (fun κ : P → St => κ p = c00),
    (∏ q ∈ Finset.univ.erase p, w q (κ q)) * (if B (Function.update κ p y) then 1 else 0)

open Classical in
/-- The event `B` is constant, or requires one specified bit, or requires at least one bit of the pair
(`chapter-rotor-basic.tex` lines 2033-2037): `1_B(00) + 1_B(11) ≤ 1_B(01) + 1_B(10)`. -/
def Submod (B : (P → St) → Prop) : Prop :=
  ∀ (κ : P → St) (p : P),
    ((if B (Function.update κ p c00) then 1 else 0) + (if B (Function.update κ p c11) then 1 else 0) : ℝ) ≤
      (if B (Function.update κ p c01) then 1 else 0) + (if B (Function.update κ p c10) then 1 else 0)

theorem pr_update (w : P → St → ℝ) (σ : St → ℝ) (p : P) (B : (P → St) → Prop) :
    pr (Function.update w p σ) B = ∑ y : St, σ y * Gp w p B y := by
  classical
  unfold pr Gp
  have h1 : ∀ κ : P → St, (∏ q, Function.update w p σ q (κ q)) =
      σ (κ p) * ∏ q ∈ Finset.univ.erase p, w q (κ q) := by
    intro κ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  simp_rw [h1]
  rw [← Finset.sum_fiberwise Finset.univ (fun κ : P → St => κ p)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun κ => Function.update κ p c00) (fun κ => Function.update κ p y)
    ?_ ?_ ?_ ?_ ?_
  · intro κ _; simp
  · intro κ _; simp
  · intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    simp [hκ]
  · intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    simp [hκ]
  · intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    have hR : ∏ q ∈ Finset.univ.erase p, w q (Function.update κ p c00 q) =
        ∏ q ∈ Finset.univ.erase p, w q (κ q) :=
      Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    have hB : Function.update (Function.update κ p c00) p y = κ := by
      rw [Function.update_idem, ← hκ, Function.update_eq_self]
    rw [hR, hB, hκ]
    ring

theorem Gp_submod (w : P → St → ℝ) (hw : ∀ q y, 0 ≤ w q y) (p : P) (B : (P → St) → Prop) (hB : Submod B) :
    Gp w p B c00 + Gp w p B c11 ≤ Gp w p B c01 + Gp w p B c10 := by
  classical
  unfold Gp
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun κ _ => ?_
  have hR : 0 ≤ ∏ q ∈ Finset.univ.erase p, w q (κ q) := Finset.prod_nonneg fun q _ => hw q _
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hB κ p) hR

theorem pr_id_le_ind (w : P → St → ℝ) (hw : ∀ q y, 0 ≤ w q y) (p : P) (B : (P → St) → Prop) (hB : Submod B) :
    pr (Function.update w p wId) B ≤ pr (Function.update w p wInd) B := by
  rw [pr_update, pr_update, sum_St, sum_St]
  have := Gp_submod w hw p B hB
  simp only [wId, wInd, c00, c01, c10, c11]
  simp
  linarith

theorem pr_ind_le_comp (w : P → St → ℝ) (hw : ∀ q y, 0 ≤ w q y) (p : P) (B : (P → St) → Prop) (hB : Submod B) :
    pr (Function.update w p wInd) B ≤ pr (Function.update w p wComp) B := by
  rw [pr_update, pr_update, sum_St, sum_St]
  have := Gp_submod w hw p B hB
  simp only [wComp, wInd, c00, c01, c10, c11]
  simp
  linarith

theorem pr_const_mono (σ₀ σ₁ : St → ℝ) (h0 : ∀ y, 0 ≤ σ₀ y) (h1 : ∀ y, 0 ≤ σ₁ y) (B : (P → St) → Prop)
    (h : ∀ (w : P → St → ℝ), (∀ q y, 0 ≤ w q y) → ∀ p, pr (Function.update w p σ₀) B ≤ pr (Function.update w p σ₁) B) :
    pr (fun _ => σ₀) B ≤ pr (fun _ => σ₁) B := by
  classical
  have key : ∀ s : Finset P, pr (fun _ => σ₀) B ≤ pr (fun q => if q ∈ s then σ₁ else σ₀) B := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      refine ih.trans ?_
      have hnn : ∀ q y, 0 ≤ (fun q => if q ∈ s then σ₁ else σ₀) q y := by
        intro q y; dsimp only; split_ifs <;> simp [h0, h1]
      have e0 : (fun q => if q ∈ s then σ₁ else σ₀) = Function.update (fun q => if q ∈ s then σ₁ else σ₀) p σ₀ := by
        funext q
        by_cases hq : q = p
        · subst hq; simp [hp]
        · simp [Function.update_of_ne hq]
      have e1 : (fun q => if q ∈ insert p s then σ₁ else σ₀) = Function.update (fun q => if q ∈ s then σ₁ else σ₀) p σ₁ := by
        funext q
        by_cases hq : q = p
        · subst hq; simp
        · simp [hq]
      rw [e1]
      conv_lhs => rw [e0]
      exact h _ hnn p
  simpa using key Finset.univ

theorem wId_nonneg (y : St) : 0 ≤ wId y := by unfold wId; split_ifs <;> norm_num
theorem wInd_nonneg (y : St) : 0 ≤ wInd y := by unfold wInd; norm_num
theorem wComp_nonneg (y : St) : 0 ≤ wComp y := by unfold wComp; split_ifs <;> norm_num

/-- First replacement of the book (`chapter-rotor-basic.tex` lines 2023-2037): identical to independent bits. -/
theorem pr_id_le_ind_const (B : (P → St) → Prop) (hB : Submod B) :
    pr (fun _ => wId) B ≤ pr (fun _ => wInd) B :=
  pr_const_mono wId wInd wId_nonneg wInd_nonneg B fun w hw p => pr_id_le_ind w hw p B hB

/-- Second replacement of the book: independent to complementary bits. -/
theorem pr_ind_le_comp_const (B : (P → St) → Prop) (hB : Submod B) :
    pr (fun _ => wInd) B ≤ pr (fun _ => wComp) B :=
  pr_const_mono wInd wComp wInd_nonneg wComp_nonneg B fun w hw p => pr_ind_le_comp w hw p B hB

end Finite

/-! ### Part B: the three laws of a pair of bits, and the finite reduction -/

section Measures

example : DiscreteMeasurableSpace (Bool → Bool) := inferInstance

theorem bern_singleton (b : Bool) : bernoulliLaw (1 / 2) {b} = ENNReal.ofReal (1 / 2) := by
  cases b
  · simp [bernoulliLaw]
    rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  · simp [bernoulliLaw]

/-- Independent fair bits. -/
noncomputable def τInd : Measure St := Measure.infinitePi fun _ : Bool => bernoulliLaw (1 / 2)
/-- Identical fair bits. -/
noncomputable def τId : Measure St := (bernoulliLaw (1 / 2)).map (fun b _ => b)
/-- Complementary fair bits. -/
noncomputable def τComp : Measure St := (bernoulliLaw (1 / 2)).map (fun b s => xor b s)

instance : IsProbabilityMeasure τId := Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
instance : IsProbabilityMeasure τComp := Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
instance : IsProbabilityMeasure τInd := by unfold τInd; infer_instance

theorem τInd_singleton (y : St) : τInd {y} = ENNReal.ofReal (wInd y) := by
  unfold τInd
  rw [Measure.infinitePi_singleton_of_fintype]
  simp only [bern_singleton, Fintype.prod_bool, wInd]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem τId_singleton (y : St) : τId {y} = ENNReal.ofReal (wId y) := by
  unfold τId wId
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)]
  by_cases h : y false = y true
  · have : (fun (b : Bool) (_ : Bool) => b) ⁻¹' {y} = {y false} := by
      ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hb; rw [← hb]
      · intro hb; funext s; cases s <;> simp [hb, h]
    rw [this, bern_singleton, if_pos h]
  · have : (fun (b : Bool) (_ : Bool) => b) ⁻¹' {y} = ∅ := by
      ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hb; apply h; rw [← hb]
    rw [this, if_neg h]; simp

theorem τComp_singleton (y : St) : τComp {y} = ENNReal.ofReal (wComp y) := by
  unfold τComp wComp
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)]
  by_cases h : y false = y true
  · have : (fun (b : Bool) (s : Bool) => xor b s) ⁻¹' {y} = ∅ := by
      ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hb
      have h1 : xor b false = y false := congrFun hb false
      have h2 : xor b true = y true := congrFun hb true
      generalize y false = a at h1 h
      generalize y true = c at h2 h
      cases a <;> cases b <;> cases c <;> simp_all
    rw [this, if_pos h]; simp
  · have : (fun (b : Bool) (s : Bool) => xor b s) ⁻¹' {y} = {y false} := by
      ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hb; have := congrFun hb false; simpa using this
      · intro hb; funext s
        have h' : y true = !(y false) := by cases h1 : y false <;> cases h2 : y true <;> simp_all
        cases s
        · simp [hb]
        · simp [h', hb]
    rw [this, bern_singleton, if_neg h]

end Measures

/-! ### Part C: finite unions and countable unions of cylinders -/

section Reduction

variable {P : Type*} [DecidableEq P]

/-- A set of bits uses at most one bit of each pair. -/
def Transv (c : Finset (P × Bool)) : Prop := ∀ i ∈ c, ∀ j ∈ c, i.1 = j.1 → i = j

/-- Some cylinder `c ∈ S` of bits has all its bits equal to `1`. -/
def EvC (S : Finset (Finset (P × Bool))) (κ : P → St) : Prop := ∃ c ∈ S, ∀ i ∈ c, κ i.1 i.2 = true

/-- The cylinder union as an event of the finite product over `I`. -/
def EvI (S : Finset (Finset (P × Bool))) (I : Finset P) (κ : I → St) : Prop :=
  ∃ c ∈ S, ∀ i ∈ c, ∃ h : i.1 ∈ I, κ ⟨i.1, h⟩ i.2 = true

theorem submod_EvI (S : Finset (Finset (P × Bool))) (hS : ∀ c ∈ S, Transv c) (I : Finset P)
    (hI : ∀ c ∈ S, ∀ i ∈ c, i.1 ∈ I) : Submod (EvI S I) := by
  classical
  intro κ p
  have hbit : ∀ (y : St), EvI S I (Function.update κ p y) ↔ ∃ c ∈ S,
      (∀ i ∈ c, i.1 ≠ p.1 → ∃ h : i.1 ∈ I, κ ⟨i.1, h⟩ i.2 = true) ∧ (∀ i ∈ c, i.1 = p.1 → y i.2 = true) := by
    intro y
    unfold EvI
    refine exists_congr fun c => and_congr_right fun hc => ?_
    constructor
    · intro h
      refine ⟨fun i hi hne => ?_, fun i hi he => ?_⟩
      · obtain ⟨h1, h2⟩ := h i hi
        refine ⟨h1, ?_⟩
        rwa [Function.update_of_ne (fun e => hne (by rw [← e])), ] at h2
      · obtain ⟨h1, h2⟩ := h i hi
        have : (⟨i.1, h1⟩ : I) = p := Subtype.ext he
        rwa [this, Function.update_self] at h2
    · rintro ⟨h1, h2⟩ i hi
      by_cases he : i.1 = p.1
      · have : (⟨i.1, hI c hc i hi⟩ : I) = p := Subtype.ext he
        exact ⟨hI c hc i hi, by rw [this, Function.update_self]; exact h2 i hi he⟩
      · obtain ⟨h3, h4⟩ := h1 i hi he
        exact ⟨h3, by rwa [Function.update_of_ne (fun e => he (by rw [← e]))]⟩
  have m00 : EvI S I (Function.update κ p c00) → ∀ y, EvI S I (Function.update κ p y) := by
    intro h y
    rw [hbit] at h ⊢
    obtain ⟨c, hc, h1, h2⟩ := h
    exact ⟨c, hc, h1, fun i hi he => absurd (h2 i hi he) (by simp [c00])⟩
  have t11 : EvI S I (Function.update κ p c11) → ¬ EvI S I (Function.update κ p c00) →
      EvI S I (Function.update κ p c01) ∨ EvI S I (Function.update κ p c10) := by
    intro h h0
    rw [hbit c11] at h
    rw [hbit c00] at h0
    rw [hbit c01, hbit c10, ← exists_or]
    obtain ⟨c, hc, h1, -⟩ := h
    have : ∃ i₀ ∈ c, i₀.1 = p.1 := by
      by_contra hno
      push Not at hno
      exact h0 ⟨c, hc, h1, fun i hi he => absurd he (hno i hi)⟩
    obtain ⟨i₀, hi₀, he₀⟩ := this
    have hu : ∀ i ∈ c, i.1 = p.1 → i = i₀ := fun i hi he => hS c hc i hi i₀ hi₀ (he.trans he₀.symm)
    cases hb : i₀.2
    · refine ⟨c, Or.inr ⟨hc, h1, fun i hi he => ?_⟩⟩
      have := hu i hi he
      subst this; simp [c10, hb]
    · refine ⟨c, Or.inl ⟨hc, h1, fun i hi he => ?_⟩⟩
      have := hu i hi he
      subst this; simp [c01, hb]
  by_cases h00 : EvI S I (Function.update κ p c00)
  · rw [if_pos h00, if_pos (m00 h00 c01), if_pos (m00 h00 c10), if_pos (m00 h00 c11)]
  · by_cases h11 : EvI S I (Function.update κ p c11)
    · rcases t11 h11 h00 with h | h
      · rw [if_neg h00, if_pos h11, if_pos h]; split_ifs <;> norm_num
      · rw [if_neg h00, if_pos h11, if_pos h]; split_ifs <;> norm_num
    · rw [if_neg h00, if_neg h11]; split_ifs <;> norm_num

end Reduction

section Chain

variable {P : Type*} [Countable P] [DecidableEq P]

theorem measure_eq_pr (w : St → ℝ) (hw : ∀ y, 0 ≤ w y) (τ : Measure St) [IsProbabilityMeasure τ] (hτ : ∀ y, τ {y} = ENNReal.ofReal (w y))
    (I : Finset P) (B : (I → St) → Prop) :
    Measure.infinitePi (fun _ : P => τ) {κ | B (I.restrict κ)} = ENNReal.ofReal (pr (fun _ : I => w) B) := by
  classical
  have hm : {κ : P → St | B (I.restrict κ)} = I.restrict ⁻¹' {x | B x} := rfl
  rw [hm, ← Measure.map_apply (Finset.measurable_restrict I) (MeasurableSet.of_discrete),
    Measure.infinitePi_map_restrict]
  have h1 : {x : I → St | B x} = ↑(Finset.univ.filter (fun x : I → St => B x)) := by ext; simp
  rw [h1, ← sum_measure_singleton]
  simp only [Measure.pi_singleton, hτ]
  rw [Finset.sum_congr rfl (fun x _ => (ENNReal.ofReal_prod_of_nonneg (fun i _ => hw (x i))).symm),
    ← ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.prod_nonneg fun i _ => hw (x i))]
  congr 1
  unfold pr
  rw [Finset.sum_filter]
  simp [mul_ite]

/-- The support `I` of a finite family of cylinders. -/
def supp (S : Finset (Finset (P × Bool))) : Finset P := S.biUnion fun c => c.image Prod.fst

omit [Countable P] in
theorem mem_supp {S : Finset (Finset (P × Bool))} : ∀ c ∈ S, ∀ i ∈ c, i.1 ∈ supp S := fun c hc i hi =>
  Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩

omit [Countable P] in
theorem EvC_eq (S : Finset (Finset (P × Bool))) :
    {κ : P → St | EvC S κ} = {κ | EvI S (supp S) ((supp S).restrict κ)} := by
  ext κ
  simp only [Set.mem_setOf_eq, EvC, EvI, Finset.restrict]
  refine exists_congr fun c => and_congr_right fun hc => ?_
  exact ⟨fun h i hi => ⟨mem_supp c hc i hi, h i hi⟩, fun h i hi => (h i hi).elim fun _ h => h⟩

/-- Finite unions of cylinders: identical ≤ independent ≤ complementary
(`chapter-rotor-basic.tex` lines 2023-2042). -/
theorem finite_chain (S : Finset (Finset (P × Bool))) (hS : ∀ c ∈ S, Transv c) :
    Measure.infinitePi (fun _ : P => τId) {κ | EvC S κ} ≤ Measure.infinitePi (fun _ : P => τInd) {κ | EvC S κ} ∧
    Measure.infinitePi (fun _ : P => τInd) {κ | EvC S κ} ≤ Measure.infinitePi (fun _ : P => τComp) {κ | EvC S κ} := by
  rw [EvC_eq]
  have hsub := submod_EvI S hS (supp S) (mem_supp (S := S))
  rw [measure_eq_pr wId wId_nonneg τId τId_singleton, measure_eq_pr wInd wInd_nonneg τInd τInd_singleton,
    measure_eq_pr wComp wComp_nonneg τComp τComp_singleton]
  exact ⟨ENNReal.ofReal_le_ofReal (pr_id_le_ind_const _ hsub), ENNReal.ofReal_le_ofReal (pr_ind_le_comp_const _ hsub)⟩

/-- Countable unions of cylinders. -/
def EvC' (𝒞 : Set (Finset (P × Bool))) (κ : P → St) : Prop := ∃ c ∈ 𝒞, ∀ i ∈ c, κ i.1 i.2 = true

omit [Countable P] in
theorem EvC'_eq (𝒞 : Set (Finset (P × Bool))) :
    {κ : P → St | EvC' 𝒞 κ} = ⋃ F : Finset 𝒞, {κ | EvC (F.image Subtype.val) κ} := by
  ext κ
  simp only [Set.mem_setOf_eq, EvC', EvC, Set.mem_iUnion]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨{⟨c, hc⟩}, c, by simp, h⟩
  · rintro ⟨F, c, hc, h⟩
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨c'.1, c'.2, h⟩

omit [Countable P] [DecidableEq P] in
theorem EvC_mono {F G : Finset (Finset (P × Bool))} (h : F ⊆ G) {κ : P → St} (hκ : EvC F κ) : EvC G κ := by
  obtain ⟨c, hc, hh⟩ := hκ
  exact ⟨c, h hc, hh⟩

/-- Replacing the law of the pairs, one at a time, does not decrease the probability of a union of cylinders
that use at most one bit of each pair (`chapter-rotor-basic.tex` lines 2023-2042). -/
theorem chain (𝒞 : Set (Finset (P × Bool))) (h𝒞 : ∀ c ∈ 𝒞, Transv c) :
    Measure.infinitePi (fun _ : P => τId) {κ | EvC' 𝒞 κ} ≤ Measure.infinitePi (fun _ : P => τInd) {κ | EvC' 𝒞 κ} ∧
    Measure.infinitePi (fun _ : P => τInd) {κ | EvC' 𝒞 κ} ≤ Measure.infinitePi (fun _ : P => τComp) {κ | EvC' 𝒞 κ} := by
  have hmono : Monotone (fun F : Finset 𝒞 => {κ : P → St | EvC (F.image Subtype.val) κ}) :=
    fun F G hFG κ hκ => EvC_mono (Finset.image_subset_image hFG) hκ
  have hT : ∀ F : Finset 𝒞, ∀ c ∈ F.image Subtype.val, Transv c := by
    intro F c hc
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hc
    exact h𝒞 _ c'.2
  rw [EvC'_eq]
  have hd := hmono.directed_le
  rw [hd.measure_iUnion, hd.measure_iUnion, hd.measure_iUnion]
  exact ⟨iSup_mono fun F => (finite_chain _ (hT F)).1, iSup_mono fun F => (finite_chain _ (hT F)).2⟩

end Chain

/-! ### Part D: the laws of the three bit configurations -/

section Laws

variable {P : Type*}

/-- Identical bits: the law `τId` at each pair is the image of a fair bit. -/
theorem id_law :
    (Measure.infinitePi (fun _ : P => bernoulliLaw (1 / 2))).map (fun ω p => fun _ : Bool => ω p) =
      Measure.infinitePi (fun _ : P => τId) :=
  Measure.infinitePi_map_pi (μ := fun _ : P => bernoulliLaw (1 / 2)) (f := fun _ (b : Bool) (_ : Bool) => b)
    fun _ => Measurable.of_discrete

/-- Complementary bits: the law `τComp` at each pair is the image of a fair bit. -/
theorem comp_law :
    (Measure.infinitePi (fun _ : P => bernoulliLaw (1 / 2))).map (fun ω p => fun s : Bool => xor (ω p) s) =
      Measure.infinitePi (fun _ : P => τComp) :=
  Measure.infinitePi_map_pi (μ := fun _ : P => bernoulliLaw (1 / 2)) (f := fun _ (b : Bool) (s : Bool) => xor b s)
    fun _ => Measurable.of_discrete

/-- Independent bits, relabelled through an equivalence of the bits with `P × Bool`. -/
theorem ind_law {ι : Type*} (e : ι ≃ P × Bool) :
    (Measure.infinitePi (fun _ : ι => bernoulliLaw (1 / 2))).map (fun β p s => β (e.symm (p, s))) =
      Measure.infinitePi (fun _ : P => τInd) := by
  have h1 := Measure.infinitePi_map_piCongrLeft (X := fun _ : P × Bool => Bool)
    (μ := fun _ => bernoulliLaw (1 / 2)) e
  have h2 := Measure.infinitePi_map_curry (ι := P) (κ := Bool) (X := Bool) (fun _ _ => bernoulliLaw (1 / 2))
  have hf : (fun (β : ι → Bool) (p : P) (s : Bool) => β (e.symm (p, s))) =
      (MeasurableEquiv.curry P Bool Bool) ∘ (MeasurableEquiv.piCongrLeft (fun _ : P × Bool => Bool) e) := by
    funext β p s
    simp [MeasurableEquiv.curry, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [hf, ← Measure.map_map (MeasurableEquiv.curry P Bool Bool).measurable
    (MeasurableEquiv.piCongrLeft (fun _ : P × Bool => Bool) e).measurable, h1, h2]
  rfl

end Laws

/-! ### Part E: the rotor law as a function of two fair bits per vertex -/

section Rotor

open Percolation

/-- Two fair bits `(a, b)` at a vertex determine its rotor: the Gray code `(0,0) ↦ 0, (0,1) ↦ 1, (1,1) ↦ 2, (1,0) ↦ 3`. -/
def hSite : (Bool → Bool) ≃ Fin 4 where
  toFun f := if f false then (if f true then 2 else 3) else (if f true then 1 else 0)
  invFun r := fun s => if s then decide (r = 1 ∨ r = 2) else decide (r = 2 ∨ r = 3)
  left_inv f := by
    funext s
    revert s f
    decide
  right_inv r := by revert r; decide

theorem uniform_hSite : (Measure.infinitePi (fun _ : Bool => bernoulliLaw (1 / 2))).map hSite = uniformLaw 4 := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply (Measurable.of_discrete) (measurableSet_singleton k)]
  have : hSite ⁻¹' {k} = {hSite.symm k} := by
    ext f; simp [Equiv.eq_symm_apply]
  rw [this, Measure.infinitePi_singleton_of_fintype]
  simp only [bern_singleton, Fintype.prod_bool, uniformLaw]
  rw [← ENNReal.ofReal_mul (by norm_num), show (1 / 2 : ℝ) * (1 / 2) = (4 : ℝ)⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

/-- The rotors at the vertices of `ℤ²`, as a function of two fair bits per vertex. -/
theorem rotor_law :
    (Measure.infinitePi (fun _ : Vtx × Bool => bernoulliLaw (1 / 2))).map
        (fun ω u => hSite (fun s => ω (u, s))) =
      Measure.infinitePi (fun _ : Vtx => uniformLaw 4) := by
  have h2 := Measure.infinitePi_map_curry (ι := Vtx) (κ := Bool) (X := Bool) (fun _ _ => bernoulliLaw (1 / 2))
  have h3 := Measure.infinitePi_map_pi (μ := fun _ : Vtx => Measure.infinitePi (fun _ : Bool => bernoulliLaw (1 / 2)))
    (f := fun _ (g : Bool → Bool) => hSite g) (fun _ => Measurable.of_discrete)
  have hf : (fun (ω : Vtx × Bool → Bool) (u : Vtx) => hSite (fun s => ω (u, s))) =
      (fun (x : Vtx → Bool → Bool) (u : Vtx) => hSite (x u)) ∘ (MeasurableEquiv.curry Vtx Bool Bool) := by
    funext ω u; rfl
  rw [hf, ← Measure.map_map (by fun_prop) (MeasurableEquiv.curry Vtx Bool Bool).measurable, h2, h3]
  simp only [uniform_hSite]

end Rotor

end LaplacianGrowth.SquareCycles
