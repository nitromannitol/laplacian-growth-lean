import LaplacianGrowth.Divisible.OdometerLimit
import LaplacianGrowth.Book.Statements.DefinitionsDivisible

/-!
# Identification of definitions of the divisible sandpile (book pin `65beea4`)

Proofs of the statements of `LaplacianGrowth/Book/Statements/DefinitionsDivisible.lean`: the library declarations
`Digraph.DivStabilizes`, `Digraph.IsTopplingProcedure`, `Digraph.procOdometer`, `Digraph.IsStabilizing` and
`Digraph.IsLegalProc` are the book's definitions `d.def:stabilizable` (`divisible-foundations.tex` lines 105-111),
`d.toppling` (`chapter-divisible-sandpile.tex` lines 189-211), the odometer of a toppling procedure (lines 234-244),
`d.defstab` (lines 253-257) and `d.legal-toppling` (lines 288-298). These are definitions: there is no printed proof;
the proofs below only unfold the library declarations and identify a supremum or a left limit with the printed limit
(`d.def:stabilizable` and `d.defstab`: the library theorems of `LaplacianGrowth.Divisible.OdometerLimit`).
-/

open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

open LaplacianGrowth.Divisible.OdometerLimit

/-- `d.def:stabilizable` (`divisible-foundations.tex` lines 105-111; `Digraph.DivStabilizes`): the library theorem
`LaplacianGrowth.Divisible.OdometerLimit.divStabilizes_iff_odometer_limit`. -/
theorem d_def_stabilizable : Statement.d_def_stabilizable :=
  divStabilizes_iff_odometer_limit

/-- `d.toppling` (`chapter-divisible-sandpile.tex` lines 189-211; `Digraph.IsTopplingProcedure`): the fields of the
library structure are the printed conditions. Borel measurability on `[0,∞) × V × ℝ^V` is the field `measurable`
(measurability in `(t, σ)` for each `v`) since `V` is countable (`Digraph.countable_of_isStronglyConnected`) and
discrete (`borel_measurable_iff`); "strictly decreasing" is `StrictAnti` (`strictAnti_nat_of_succ_lt`). -/
theorem d_toppling : Statement.d_toppling := by
  intro V _ G _ _ hc _ U
  haveI : Countable V := countable_of_isStronglyConnected G hc
  constructor
  · intro h
    exact ⟨(borel_measurable_iff U).2 h.measurable, h.nonneg, h.zero,
      fun v σ => ⟨h.rightCont v σ, fun s t hst => h.mono v σ hst⟩, h.jump,
      fun σ ⟨w, τ, hτ, h1, h2⟩ => h.noBackwardChain σ ⟨w, τ, strictAnti_nat_of_succ_lt hτ, h1, h2⟩⟩
  · rintro ⟨hm, h0, hz, hmono, hj, hb⟩
    exact
      { measurable := (borel_measurable_iff U).1 hm
        nonneg := h0
        zero := hz
        mono := fun v σ a b hab => (hmono v σ).2 a b hab
        rightCont := fun v σ => (hmono v σ).1
        jump := hj
        noBackwardChain := fun σ ⟨w, τ, hτ, h1, h2⟩ =>
          hb σ ⟨w, τ, fun i => hτ (Nat.lt_succ_self i), h1, h2⟩ }

/-- The odometer of a toppling procedure (`chapter-divisible-sandpile.tex` lines 234-244; `Digraph.procOdometer`):
`U_t^σ(v)` is nondecreasing in `t` (condition (i)), so `ofReal (U_t^σ(v))` tends to its supremum, the library's
`procOdometer U σ v` (Mathlib `tendsto_atTop_iSup`). -/
theorem d_procedure_odometer : Statement.d_procedure_odometer :=
  fun _ _ _ _ _ _ hU σ v => tendsto_atTop_iSup (ENNReal.ofReal_mono.comp (hU.mono v σ))

/-- `d.defstab` (`chapter-divisible-sandpile.tex` lines 253-257; `Digraph.IsStabilizing`): the library theorem
`LaplacianGrowth.Divisible.OdometerLimit.isStabilizing_iff_limits`. -/
theorem d_defstab : Statement.d_defstab :=
  isStabilizing_iff_limits

/-- `d.legal-toppling` (`chapter-divisible-sandpile.tex` lines 288-298; `Digraph.IsLegalProc`): the library writes the
left limit `U_{t^-}^σ(w)` as `Function.leftLim`, which is the limit of `U_s^σ(w)` as `s ↑ t` for the nondecreasing
`s ↦ U_s^σ(w)` (Mathlib `Monotone.tendsto_leftLim`); for `t > 0` this limit is unique (`nhdsLT_neBot_of_exists_lt`). -/
theorem d_legal_toppling : Statement.d_legal_toppling := by
  intro V _ G _ _ _ _ U hU σ
  constructor
  · intro h v t ht a ha
    haveI := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have hae : a = fun w => Function.leftLim (fun s => U s w σ) t :=
      funext fun w => tendsto_nhds_unique (ha w) ((hU.mono w σ).tendsto_leftLim t)
    subst hae
    exact h v t ht
  · intro h v t ht
    exact h v t ht _ fun w => (hU.mono w σ).tendsto_leftLim t

end LaplacianGrowth.Book
