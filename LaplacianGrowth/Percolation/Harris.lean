import LaplacianGrowth.Sandpile.Bootstrap
import Mathlib.Probability.ProductMeasure
import Mathlib.Order.UpperLower.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# The Harris inequality

`chapter-solutions.tex` at `65beea4`, lines 5203-5211 (part (a) of the solution of Exercise `x.percolation-annulus-cycle`): increasing events
of finitely many independent Bernoulli variables are positively correlated, by induction on the number of variables, and the product form for
several events. Events are upper sets of `ι → Bool` (with `false < true` and the pointwise order), the law is the product law `prodLaw ν ι`.
-/

namespace LaplacianGrowth.Percolation

open Finset

/-- The weight of a configuration `ω` of independent coordinates, each `true` with probability `p`. -/
def wt {ι : Type*} [Fintype ι] (p : ℝ) (ω : ι → Bool) : ℝ := ∏ i, if ω i then p else 1 - p

theorem wt_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ω : ι → Bool) : 0 ≤ wt p ω :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

theorem sum_succ {N : ℕ} (F : (Fin (N + 1) → Bool) → ℝ) :
    ∑ ω, F ω = ∑ b : Bool, ∑ ω' : Fin N → Bool, F (Fin.cons b ω') := by
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem wt_cons {N : ℕ} (p : ℝ) (b : Bool) (ω : Fin N → Bool) :
    wt p (Fin.cons b ω : Fin (N + 1) → Bool) = (if b then p else 1 - p) * wt p ω := by
  simp [wt, Fin.prod_univ_succ]

theorem cons_le_cons {N : ℕ} {b b' : Bool} {ω ω' : Fin N → Bool} (hb : b ≤ b') (hω : ω ≤ ω') :
    (Fin.cons b ω : Fin (N + 1) → Bool) ≤ Fin.cons b' ω' := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hb
  · simpa using hω j

theorem harris_fin : ∀ (N : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ (f g : (Fin N → Bool) → ℝ), Monotone f → Monotone g →
    (∑ ω, wt p ω * f ω) * (∑ ω, wt p ω * g ω) ≤ ∑ ω, wt p ω * (f ω * g ω) := by
  intro N
  induction N with
  | zero =>
    intro p _ _ f g _ _
    simp [wt]
  | succ N ih =>
    intro p h0 h1 f g hf hg
    simp only [sum_succ, wt_cons, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    set s : Bool → ℝ := fun b => ∑ ω' : Fin N → Bool, wt p ω' * f (Fin.cons b ω') with hs
    set t : Bool → ℝ := fun b => ∑ ω' : Fin N → Bool, wt p ω' * g (Fin.cons b ω') with ht
    have hIH : ∀ b, s b * t b ≤ ∑ ω' : Fin N → Bool, wt p ω' * (f (Fin.cons b ω') * g (Fin.cons b ω')) := fun b =>
      ih p h0 h1 _ _ (fun a a' h => hf (cons_le_cons le_rfl h)) (fun a a' h => hg (cons_le_cons le_rfl h))
    have hst : s false ≤ s true := Finset.sum_le_sum fun ω' _ =>
      mul_le_mul_of_nonneg_left (hf (cons_le_cons (Bool.false_le _) le_rfl)) (wt_nonneg h0 h1 ω')
    have htt : t false ≤ t true := Finset.sum_le_sum fun ω' _ =>
      mul_le_mul_of_nonneg_left (hg (cons_le_cons (Bool.false_le _) le_rfl)) (wt_nonneg h0 h1 ω')
    have key : ∀ (c : ℝ) (h : (Fin N → Bool) → ℝ), ∑ x, c * wt p x * h x = c * ∑ x, wt p x * h x := by
      intro c h
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [key]
    have a1 := mul_le_mul_of_nonneg_left (hIH true) h0
    have a2 := mul_le_mul_of_nonneg_left (hIH false) (sub_nonneg.2 h1)
    have a3 := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 htt))
    simp only [hs, ht] at a1 a2 a3
    nlinarith [a1, a2, a3]

theorem harris_real {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (f g : (ι → Bool) → ℝ) (hf : Monotone f) (hg : Monotone g) :
    (∑ ω, wt p ω * f ω) * (∑ ω, wt p ω * g ω) ≤ ∑ ω, wt p ω * (f ω * g ω) := by
  let e := Fintype.equivFin ι
  let Ψ : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have hΨ : ∀ ω' i, Ψ ω' i = ω' (e i) := fun ω' i => by simp [Ψ]
  have hw : ∀ ω', wt p (Ψ ω') = wt p ω' := by
    intro ω'
    unfold wt
    rw [← Equiv.prod_comp e]
    exact Finset.prod_congr rfl fun i _ => by rw [hΨ]
  have hmono : Monotone Ψ := fun a b hab i => by rw [hΨ, hΨ]; exact hab _
  have hs : ∀ F : (ι → Bool) → ℝ, ∑ ω, wt p ω * F ω = ∑ ω', wt p ω' * F (Ψ ω') := by
    intro F
    rw [← Ψ.sum_comp]
    exact Finset.sum_congr rfl fun ω' _ => by rw [hw]
  rw [hs f, hs g, hs (fun ω => f ω * g ω)]
  exact harris_fin _ p h0 h1 (fun ω' => f (Ψ ω')) (fun ω' => g (Ψ ω')) (hf.comp hmono) (hg.comp hmono)

open MeasureTheory

/-- The product law on `ι → Bool` of independent coordinates with law `ν` (for `ν = bernoulliLaw p`: independent Bernoulli(`p`)). -/
noncomputable def prodLaw (ν : Measure Bool) (ι : Type*) [Fintype ι] : Measure (ι → Bool) := Measure.pi fun _ => ν

section Measure

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : Measure Bool) [IsProbabilityMeasure ν]

instance : IsProbabilityMeasure (prodLaw ν ι) := by unfold prodLaw; infer_instance

theorem prob_false_toReal : (ν {false}).toReal = 1 - (ν {true}).toReal := by
  have h : ν {true} + ν {false} = 1 := by
    rw [← measure_union (by simp) (measurableSet_singleton _)]
    have : ({true} ∪ {false} : Set Bool) = Set.univ := Set.ext fun b => by cases b <;> simp
    rw [this, measure_univ]
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  simp at h2
  linarith

theorem prodLaw_real (A : Set (ι → Bool)) :
    (prodLaw ν ι A).toReal = ∑ ω, wt (ν {true}).toReal ω * A.indicator (fun _ => (1 : ℝ)) ω := by
  classical
  have hA : A = ↑(Finset.univ.filter (· ∈ A)) := by ext; simp
  have hμ : prodLaw ν ι A = ∑ ω ∈ Finset.univ.filter (· ∈ A), prodLaw ν ι {ω} := by
    rw [sum_measure_singleton]
    exact congrArg _ hA
  rw [hμ, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  have hind : ∀ ω, wt (ν {true}).toReal ω * A.indicator (fun _ => (1 : ℝ)) ω = if ω ∈ A then wt (ν {true}).toReal ω else 0 := by
    intro ω; by_cases h : ω ∈ A <;> simp [h]
  simp only [hind]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold prodLaw
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  unfold wt
  refine Finset.prod_congr rfl fun i _ => ?_
  cases ω i
  · simp [prob_false_toReal]
  · simp

omit [Fintype ι] [DecidableEq ι] in
theorem indicator_monotone {A : Set (ι → Bool)} (hA : IsUpperSet A) : Monotone (A.indicator (fun _ => (1 : ℝ))) := by
  intro a b hab
  by_cases ha : a ∈ A
  · simp [ha, hA hab ha]
  · by_cases hb : b ∈ A <;> simp [ha, hb]

/-- **Harris inequality** (`chapter-solutions.tex` line 5203, part (a) of `x.percolation-annulus-cycle`): increasing events of finitely many
independent coordinates are positively correlated. -/
theorem harris {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodLaw ν ι A * prodLaw ν ι B ≤ prodLaw ν ι (A ∩ B) := by
  have hp0 : 0 ≤ (ν {true}).toReal := ENNReal.toReal_nonneg
  have hp1 : (ν {true}).toReal ≤ 1 := by
    have : ν {true} ≤ 1 := by rw [← measure_univ (μ := ν)]; exact measure_mono (Set.subset_univ _)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
  have h := harris_real (ι := ι) _ hp0 hp1 _ _ (indicator_monotone hA) (indicator_monotone hB)
  have hAB : (A ∩ B).indicator (fun _ => (1 : ℝ)) = fun ω => A.indicator (fun _ => (1 : ℝ)) ω * B.indicator (fun _ => (1 : ℝ)) ω := by
    ext ω; by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) (measure_ne_top _ _),
    ENNReal.toReal_mul, prodLaw_real ν A, prodLaw_real ν B, prodLaw_real ν (A ∩ B), hAB]
  exact h

/-- The product form (`chapter-solutions.tex` line 5203, last sentence): `ℙ(⋂ A_k) ≥ ∏ ℙ(A_k)` for increasing events. -/
theorem harris_prod {κ : Type*} (s : Finset κ) (A : κ → Set (ι → Bool)) (hA : ∀ k, IsUpperSet (A k)) :
    ∏ k ∈ s, prodLaw ν ι (A k) ≤ prodLaw ν ι (⋂ k ∈ s, A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.set_biInter_insert]
    calc prodLaw ν ι (A a) * ∏ k ∈ s, prodLaw ν ι (A k) ≤ prodLaw ν ι (A a) * prodLaw ν ι (⋂ k ∈ s, A k) :=
          mul_le_mul_right ih _
      _ ≤ prodLaw ν ι (A a ∩ ⋂ k ∈ s, A k) := harris ν (hA a) (isUpperSet_iInter₂ fun k _ => hA k)

end Measure

/-- Harris inequality for independent Bernoulli(`p`) variables indexed by a finite type. -/
theorem harris_bernoulli {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodLaw (bernoulliLaw p) ι A * prodLaw (bernoulliLaw p) ι B ≤ prodLaw (bernoulliLaw p) ι (A ∩ B) := by
  haveI := bernoulliLaw_isProb h0 h1
  exact harris _ hA hB

end LaplacianGrowth.Percolation
