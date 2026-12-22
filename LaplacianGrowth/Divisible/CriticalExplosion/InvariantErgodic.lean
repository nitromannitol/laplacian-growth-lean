/-
An i.i.d. law on an infinite graph is invariant and ergodic for a transitive group of
automorphisms (`CriticalExplosion.IidInvariantErgodic`).

Invariance: the action of a permutation is a shift of the coordinates, which preserves the product measure.
Ergodicity: an invariant event `A` is approximated by a cylinder `C` on a finite set `s`. Some `γ ∈ Γ` moves `s` off
itself, so `C` and `γ C` are independent, and hence `P A = P A * P A`. The element `γ` depends on `s`, so the
one-map lemma `LatticeProb.ergodic_coordShift_infinitePi` does not apply; its estimate is repeated here.

That `γ` exists is obtained from B. H. Neumann's lemma on coset covers: otherwise `Γ` is covered by the cosets
`{g | g a = b}`, `a, b ∈ s`, so some stabilizer has finite index, and its orbit, which is all of `V`, is finite.
Only `V` infinite and `Γ` transitive are used.
-/
import LaplacianGrowth.Divisible.CriticalExplosion.Defs
import LatticeProb.Prob.ZeroOne
import Mathlib.GroupTheory.CosetCover

namespace LaplacianGrowth.CriticalExplosion

open LaplacianGrowth LaplacianGrowth.Digraph MeasureTheory
open scoped symmDiff Pointwise

universe u

/-- A group of permutations that is transitive on an infinite set moves every finite set off itself. -/
theorem exists_mem_forall_notMem {V : Type u} [Infinite V] (Γ : Subgroup (Equiv.Perm V))
    (htrans : ∀ x y : V, ∃ φ ∈ Γ, φ x = y) (s : Finset V) : ∃ γ ∈ Γ, ∀ a ∈ s, γ a ∉ s := by
  classical
  by_contra h
  push Not at h
  -- for each pair `p` with a `g ∈ Γ` taking `p.1` to `p.2`, the set of all such `g` is a left coset of a stabilizer
  let T : Finset (V × V) := (s ×ˢ s).filter fun p => ∃ g : Γ, g • p.1 = p.2
  have hT : ∀ p ∈ T, ∃ g : Γ, g • p.1 = p.2 := fun p hp => (Finset.mem_filter.1 hp).2
  choose! g hg using hT
  have hcover : ⋃ p ∈ T, g p • (MulAction.stabilizer Γ p.1 : Set Γ) = Set.univ := by
    rw [Set.iUnion₂_eq_univ_iff]
    intro γ
    obtain ⟨a, ha, hγa⟩ := h γ.1 γ.2
    have hpT : (a, γ • a) ∈ T :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hγa⟩, γ, rfl⟩
    refine ⟨(a, γ • a), hpT, ?_⟩
    rw [mem_leftCoset_iff, SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    exact (hg _ hpT).symm
  obtain ⟨p, -, hfin⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcover
  have horb : MulAction.orbit Γ p.1 = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨φ, hφ, rfl⟩ := htrans p.1 y
    exact ⟨⟨φ, hφ⟩, rfl⟩
  have : Finite (MulAction.orbit Γ p.1) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer Γ p.1).symm
  rw [horb] at this
  exact Set.infinite_univ (Set.toFinite (Set.univ : Set V))

/-- The action of a permutation on configurations is the coordinate shift along its inverse. -/
theorem configAct_eq_coordShift {V : Type u} (φ : Equiv.Perm V) :
    configAct φ = LatticeProb.coordShift (X := ℝ) ⇑(φ⁻¹) := rfl

/-- An i.i.d. law is preserved by every permutation of the vertices. -/
theorem measurePreserving_configAct {V : Type u} (ν : Measure ℝ) [IsProbabilityMeasure ν] (φ : Equiv.Perm V) :
    MeasurePreserving (configAct φ) (iidLaw V ν) (iidLaw V ν) := by
  rw [configAct_eq_coordShift]
  exact LatticeProb.measurePreserving_coordShift (fun _ : V => ν) (φ⁻¹).injective fun _ => rfl

/-- **Zero-one law.** An event invariant under a transitive group has probability `0` or `1` under an i.i.d. law on an
infinite set. -/
theorem iidLaw_eq_zero_or_one {V : Type u} [Infinite V] (Γ : Subgroup (Equiv.Perm V))
    (htrans : ∀ x y : V, ∃ φ ∈ Γ, φ x = y) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {A : Set (V → ℝ)} (hA : MeasurableSet A) (hinv : ∀ φ ∈ Γ, configAct φ ⁻¹' A = A) :
    iidLaw V ν A = 0 ∨ iidLaw V ν A = 1 := by
  classical
  set μ : Measure (V → ℝ) := iidLaw V ν with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; unfold iidLaw; infer_instance
  -- `|μ A - μ A * μ A| < 4 ε` for every `ε > 0`
  have key : ∀ ε : ℝ, 0 < ε → |μ.real A - μ.real A * μ.real A| < 4 * ε := by
    intro ε hε
    obtain ⟨B, hBC, hBA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
      (isSetRing_measurableCylinders (α := fun _ : V => ℝ))
      ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.2 isSetAlgebra_measurableCylinders.univ_mem, by simp⟩
      generateFrom_measurableCylinders.symm hA (ENNReal.ofReal_pos.2 hε)
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders B).1 hBC
    set B : Set (V → ℝ) := cylinder s S with hB
    have hBm : MeasurableSet B := MeasurableSet.cylinder s hS
    obtain ⟨γ, hγ, hmove⟩ := exists_mem_forall_notMem Γ htrans s
    have hT : MeasurePreserving (configAct γ) μ μ := measurePreserving_configAct ν γ
    have hTA : configAct γ ⁻¹' A = A := hinv γ hγ
    -- independence: `γ⁻¹` also moves `s` off itself
    have hmove' : ∀ a ∈ s, (γ⁻¹ : Equiv.Perm V) a ∉ s := by
      intro a ha hb
      exact hmove _ hb (by rwa [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])
    have hind : μ (B ∩ configAct γ ⁻¹' B) = μ B * μ B := by
      have := LatticeProb.infinitePi_inter_preimage_coordShift_cylinder (fun _ : V => ν)
        (g := ⇑(γ⁻¹)) s hmove' hS
      rw [← configAct_eq_coordShift, ← hB] at this
      change μ (B ∩ configAct γ ⁻¹' B) = μ B * μ (configAct γ ⁻¹' B) at this
      rwa [hT.measure_preimage hBm.nullMeasurableSet] at this
    have hd : μ.real (B ∆ A) < ε := ENNReal.toReal_lt_of_lt_ofReal hBA
    have h1 : |μ.real A - μ.real B| ≤ μ.real (B ∆ A) := by
      rw [symmDiff_comm]
      exact abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet hBm.nullMeasurableSet
    have h2 : |μ.real A - μ.real (B ∩ configAct γ ⁻¹' B)| ≤ 2 * μ.real (B ∆ A) := by
      have hpre : μ.real (configAct γ ⁻¹' (A ∆ B)) = μ.real (A ∆ B) := by
        simp only [measureReal_def]
        rw [hT.measure_preimage (hA.symmDiff hBm).nullMeasurableSet]
      calc |μ.real A - μ.real (B ∩ configAct γ ⁻¹' B)|
          = |μ.real (A ∩ configAct γ ⁻¹' A) - μ.real (B ∩ configAct γ ⁻¹' B)| := by
            rw [hTA, Set.inter_self]
        _ ≤ μ.real ((A ∩ configAct γ ⁻¹' A) ∆ (B ∩ configAct γ ⁻¹' B)) :=
            abs_measureReal_sub_le_measureReal_symmDiff
              (hA.inter (hT.measurable hA)).nullMeasurableSet
              (hBm.inter (hT.measurable hBm)).nullMeasurableSet
        _ ≤ μ.real ((A ∆ B) ∪ configAct γ ⁻¹' (A ∆ B)) := by
            refine measureReal_mono ?_
            intro x hx
            simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union] at hx ⊢
            tauto
        _ ≤ μ.real (A ∆ B) + μ.real (configAct γ ⁻¹' (A ∆ B)) := measureReal_union_le _ _
        _ = 2 * μ.real (B ∆ A) := by rw [hpre, symmDiff_comm]; ring
    have h3 : μ.real (B ∩ configAct γ ⁻¹' B) = μ.real B * μ.real B := by
      simp only [measureReal_def]; rw [hind, ENNReal.toReal_mul]
    rw [h3] at h2
    have hA0 : 0 ≤ μ.real A := measureReal_nonneg
    have hA1 : μ.real A ≤ 1 := measureReal_le_one
    have hB0 : 0 ≤ μ.real B := measureReal_nonneg
    have hB1 : μ.real B ≤ 1 := measureReal_le_one
    have h4 : |μ.real B * μ.real B - μ.real A * μ.real A| ≤ 2 * μ.real (B ∆ A) := by
      have : μ.real B * μ.real B - μ.real A * μ.real A =
          (μ.real B - μ.real A) * (μ.real B + μ.real A) := by ring
      rw [this, abs_mul, abs_sub_comm]
      calc |μ.real A - μ.real B| * |μ.real B + μ.real A| ≤ μ.real (B ∆ A) * 2 := by
            refine mul_le_mul h1 ?_ (abs_nonneg _) measureReal_nonneg
            rw [abs_le]; constructor <;> linarith
        _ = 2 * μ.real (B ∆ A) := by ring
    calc |μ.real A - μ.real A * μ.real A|
        ≤ |μ.real A - μ.real B * μ.real B| + |μ.real B * μ.real B - μ.real A * μ.real A| :=
          abs_sub_le _ _ _
      _ ≤ 4 * μ.real (B ∆ A) := by linarith
      _ < 4 * ε := by linarith
  have ha : μ.real A - μ.real A * μ.real A = 0 := by
    by_contra hne
    have hpos : 0 < |μ.real A - μ.real A * μ.real A| := abs_pos.2 hne
    have := key (|μ.real A - μ.real A * μ.real A| / 4) (by positivity)
    linarith
  have hreal : μ.real A = 0 ∨ μ.real A = 1 := by
    have : μ.real A * (1 - μ.real A) = 0 := by rw [← ha]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hreal with h | h
  · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top μ A)).1 h)
  · right
    rw [measureReal_def] at h
    exact (ENNReal.toReal_eq_one_iff _).1 h

/-- An i.i.d. law is invariant and ergodic. -/
theorem iidInvariantErgodic : IidInvariantErgodic.{u} := by
  intro V _ G hG Γ _ htrans ν _
  have : Infinite V := hG.2.2.2
  exact ⟨fun φ _ => (measurePreserving_configAct ν φ).map_eq,
    fun _ hA hinv => iidLaw_eq_zero_or_one Γ htrans ν hA hinv⟩

end LaplacianGrowth.CriticalExplosion
