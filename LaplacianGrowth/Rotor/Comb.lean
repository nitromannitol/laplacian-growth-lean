import LaplacianGrowth.Rotor.Circuit
import LaplacianGrowth.Rotor.LivePath
import Mathlib.Probability.Independence.Basic

/-!
# The comb in `ℤ^d`, its first-circuit labels, and Hoeffding's inequality

Book `chapter-rotor-basic.tex` at `65beea4`, lines 2086-2387 (`l.comb-circuits`, `l.comb-concentration`, `t.comb-diamond`, `c.comb-range-growth`).
-/

open MeasureTheory

namespace LaplacianGrowth

section Comb

variable {d : ℕ}

/-- The largest index `j` with `x j ≠ 0`, given that there is one (`chapter-rotor-basic.tex` lines 2098-2099, `j(x)`). -/
def combIdx (x : Fin d → ℤ) (h : ∃ j, x j ≠ 0) : Fin d :=
  (Finset.univ.filter fun j => x j ≠ 0).max' (by obtain ⟨j, hj⟩ := h; exact ⟨j, by simpa using hj⟩)

open Classical in
/-- The parent `par(x) = x - sgn(x_{j(x)}) e_{j(x)}` of `x ≠ 0` in the comb (`chapter-rotor-basic.tex` lines 2100-2103); `par 0 = 0`
(junk value). -/
noncomputable def combPar (x : Fin d → ℤ) : Fin d → ℤ :=
  if h : ∃ j, x j ≠ 0 then Function.update x (combIdx x h) (x (combIdx x h) - Int.sign (x (combIdx x h))) else x

/-- Sanity: `par 0 = 0`, and for `x ≠ 0` the parent is obtained by moving the last nonzero coordinate `j` of `x` one unit
towards `0` (`j = j(x)` is the largest index with `x j ≠ 0`). -/
example : (∀ x : Fin d → ℤ, x = 0 → combPar x = x) ∧
    ∀ x : Fin d → ℤ, x ≠ 0 → ∃ j, x j ≠ 0 ∧ (∀ k, j < k → x k = 0) ∧
      combPar x = Function.update x j (x j - Int.sign (x j)) := by
  classical
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · unfold combPar
    rw [dif_neg (by simp [hx])]
  · have h : ∃ j, x j ≠ 0 := by
      by_contra hc
      exact hx (funext fun j => by simpa using not_exists.1 hc j)
    refine ⟨combIdx x h, ?_, ?_, ?_⟩
    · have := Finset.max'_mem (Finset.univ.filter fun j => x j ≠ 0) (by obtain ⟨j, hj⟩ := h; exact ⟨j, by simpa using hj⟩)
      simpa [combIdx] using this
    · intro k hk
      by_contra hxk
      have := Finset.le_max' (Finset.univ.filter fun j => x j ≠ 0) k (by simpa using hxk)
      exact absurd hk (not_lt.2 this)
    · unfold combPar
      rw [dif_pos h]

/-- The edges of the comb (`chapter-rotor-basic.tex` line 2104): `x ≠ 0` is joined to `par x`. -/
def CombAdj (x y : Fin d → ℤ) : Prop := (x ≠ 0 ∧ y = combPar x) ∨ (y ≠ 0 ∧ x = combPar y)

/-- `G` is a rotor mechanism on the comb: a simple digraph whose edges are the comb edges with both orientations; the numbering
of the out-edges is the cyclic order of the mechanism (`chapter-rotor-basic.tex` line 2162, "fix a rotor mechanism"). -/
def IsCombMechanism (G : Digraph (Fin d → ℤ)) : Prop := G.IsSimple ∧ ∀ x y, G.Adj x y ↔ CombAdj x y

/-- The half-turn condition of `t.comb-diamond` (`chapter-rotor-basic.tex` lines 2286-2287): at every `x ≠ 0` the edges `(x, par x)` and
`(x, 2x - par x)` are half a turn apart in the cyclic order. -/
def IsCombHalfTurn (G : Digraph (Fin d → ℤ)) : Prop :=
  ∀ x : Fin d → ℤ, x ≠ 0 → ∀ i j : Fin (G.deg x), G.head x i = combPar x → G.head x j = x + x - combPar x →
    (j.val + G.deg x - i.val) % G.deg x = G.deg x / 2

/-- The graph distance from the root, `‖x‖₁` as a natural number. -/
def combDist (x : Fin d → ℤ) : ℕ := (∑ j, |x j|).toNat

/-- The edge `(v, a)` precedes the edge `(v, b)` in the cyclic order that starts just after the initial rotor and ends with it
(`chapter-rotor-basic.tex` line 2141): `rotorPos ρ v` is the position in that order. -/
def Digraph.EdgePrecedes (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (v a b : Fin d → ℤ) : Prop :=
  ∃ i j : Fin (G.deg v), G.head v i = a ∧ G.head v j = b ∧ G.rotorPos ρ v i < G.rotorPos ρ v j

open Classical in
/-- The label `h(x)` of `chapter-rotor-basic.tex` equation `eq:comb-first-circuit` (line 2144): `h(0) = 0`, and for `x ≠ 0` with
path `0 = v_0, …, v_r = x` from the root (`v_i = par^{r - i} x`, `r = ‖x]‖₁`), `h(x) = 1 + ∑_{i=1}^{r-1} 1{(v_i, v_{i-1}) precedes
(v_i, v_{i+1})}`. -/
noncomputable def Digraph.combLabel (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (x : Fin d → ℤ) : ℕ :=
  if x = 0 then 0
  else 1 + ∑ i ∈ Finset.Ico 1 (combDist x),
    if G.EdgePrecedes ρ (combPar^[combDist x - i] x) (combPar^[combDist x - (i - 1)] x) (combPar^[combDist x - (i + 1)] x)
    then 1 else 0

/-- Sanity: the label of the root is `0`. -/
example (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) : G.combLabel ρ 0 = 0 := by
  simp [Digraph.combLabel]

/-- The ball `B(0, R)` of the comb for a real radius `R` (`chapter-rotor-basic.tex` lines 2126-2129): `{x : ‖x‖₁ ≤ R}`, empty for
`R < 0`. -/
def combBall (d : ℕ) (R : ℝ) : Set (Fin d → ℤ) := {x | ((∑ j, |x j| : ℤ) : ℝ) ≤ R}

/-- Sanity: the root lies in `B(0, R)` iff `R ≥ 0`, and `B(0, R) = ∅` for `R < 0`. -/
example (d : ℕ) (R : ℝ) : ((0 : Fin d → ℤ) ∈ combBall d R ↔ 0 ≤ R) ∧ (R < 0 → combBall d R = ∅) := by
  refine ⟨by simp [combBall], fun hR => ?_⟩
  ext x
  simp only [combBall, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
  have : (0 : ℝ) ≤ ((∑ j, |x j| : ℤ) : ℝ) := by exact_mod_cast Finset.sum_nonneg fun j _ => abs_nonneg (x j)
  linarith

end Comb

/-- Hoeffding's inequality with constant `c` in the exponent (`chapter-rotor-basic.tex` line 2220): for every probability space,
every `N ≥ 1`, all independent `[0, 1]`-valued random variables `X_1, …, X_N` and every `u ≥ 0`, with `Y = ∑ X_i`,
`ℙ{|Y - 𝔼Y| > u} ≤ 2 exp(-c u² / N)`. -/
def HoeffdingWith.{u} (c : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ), 1 ≤ N → ∀ X : Fin N → Ω → ℝ,
    (∀ i, Measurable (X i)) → ProbabilityTheory.iIndepFun X P → (∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) →
      ∀ u : ℝ, 0 ≤ u →
        P {ω | u < |∑ i, X i ω - ∫ ω', ∑ i, X i ω' ∂P|} ≤ ENNReal.ofReal (2 * Real.exp (-c * u ^ 2 / N))

/-- Sanity: the inequality with `c = 0` is trivial (the bound is `2 ≥ 1`). -/
example : HoeffdingWith.{0} 0 := by
  intro Ω _ P _ N _ X _ _ _ u _
  simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
  refine (prob_le_one).trans ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end LaplacianGrowth
