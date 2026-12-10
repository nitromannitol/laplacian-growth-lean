import LaplacianGrowth.Growth.RotorAggregate.StackOdometer
import LaplacianGrowth.Stack.Existence

/-!
# The inner bound for stacks of bounded discrepancy: `t.boundeddiscrepancyinner`

Book `chapter-rotor-router-single-source.tex` ("RR", pin `65beea4`): the positivity of the odometer
`eq:freezing-odometer-positive` (label line 459, paragraph 451-463) and the theorem `t.boundeddiscrepancyinner` (label
line 467, statement lines 468-481, proof 484-491), on `ℤ^d = Fin d → ℤ` with the lattice digraph `zd d`.

* `freezing_odometer_positive` (RR 451-463): with `K` the constant of `l.stackodometer` and
  `C = max{4K, 2/log 2}`, finitely many stack moves from `nδ_0` leaving at most one particle at each site of
  `𝔹^∙(0, r - 2)` have positive odometer on `𝔹^∙(0, r - C b_ρ log n)`.
* `one_le_moveList_σ_of_mem` (FILL, RR 488-489): a site at which a legal move is made is occupied at the end.
* `boundeddiscrepancyinner` (RR 467-491): the aggregate `A^R_n` exists (library `exists_isStackAggregate_zd`,
  RR 181-185) and contains `𝔹^∙(0, r - C b_ρ log n)`.

`l.idla-fn-quadratic` (IDLA chapter) is the hypothesis `hfn`, as in `stackodometer`.
-/

namespace LaplacianGrowth.RotorAggregate

open LaplacianGrowth.Stack

variable {d : ℕ}

/-- `eq:freezing-odometer-positive` (RR 459, display 458-463; paragraph 451-457): let `K` be the constant of
`l.stackodometer` (`stackodometer`) and `C = max{4K, 2/log 2}`. For `n ≥ 2`, stacks `ρ` with `|Disc_ρ(x, y, m)| ≤ b`
(`b ≥ 1`) on every edge, `r = (n/ω_d)^{1/d}`, and finitely many stack moves `l` from `nδ_0` leaving at most one particle
at each site of `𝔹^∙(0, r - 2)`, the odometer is positive on `𝔹^∙(0, r - C b log n)`.

Proof (RR 455-457): if `|z| < r - C b log n`, then `ℓ = r - |z| > C b log n ≥ 2`, so `r > 2` and
`z ∈ 𝔹^∙(0, r - 2)`, and `l.stackodometer` gives `v(z) ≥ ℓ(ℓ/4 - K b log n) > 0`. -/
theorem freezing_odometer_positive (hd : 2 ≤ d)
    (hfn : ∀ η : ℝ, 0 < η → ∃ C : ℝ,
      ∀ n : ℝ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → η < r →
        ∀ f : (Fin d → ℤ) → ℝ,
          (∀ x ∈ zdBall d (r - η), (zd d).laplacian f x = 1 - n * (if x = 0 then 1 else 0)) →
          (∀ x ∈ (zd d).outerBoundary (zdBall d (r - η)), f x = 0) →
            ∀ z ∈ zdBall d (r - η), (r - zdNorm z) ^ 2 / (8 * d) - C ≤ f z) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Stacks (zd d)) (b : ℝ), 1 ≤ b →
      (∀ x y : Fin d → ℤ, (zd d).Adj x y → ∀ m : ℕ, |stackDisc ρ x y m| ≤ b) →
      ∀ r : ℝ, r = pointSourceRadius d n →
      ∀ l : List (Fin d → ℤ),
        (∀ x ∈ zdBall d (r - 2), (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ x ≤ 1) →
        ∀ z ∈ zdBall d (r - C * b * Real.log n), 0 < odometer l z := by
  obtain ⟨K, hK⟩ := stackodometer hd hfn
  refine ⟨max (4 * K) (2 / Real.log 2), ?_⟩
  intro n hn ρ b hb hdisc r hr l hξ z hz
  set C := max (4 * K) (2 / Real.log 2) with hC
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos hn2
  have hz' : zdNorm z < r - C * b * Real.log n := hz
  have hz0 := BallExit.zdNorm_nonneg z
  -- `C b log n ≥ 2` (RR 453, 456)
  have hCl : 2 / Real.log 2 ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 2 / Real.log 2).trans hCl
  have hCb : 2 ≤ C * b * Real.log n := by
    have h1 : 2 = 2 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hl2.ne').symm
    have h2 : 2 / Real.log 2 * Real.log 2 ≤ C * Real.log n :=
      mul_le_mul hCl hlogn hl2.le hC0
    have h3 := mul_le_mul_of_nonneg_left hb (mul_nonneg hC0 (by linarith : (0 : ℝ) ≤ Real.log n))
    linarith
  -- so `ℓ > 2`, `r > 2` and `z ∈ 𝔹^∙(0, r - 2)` (RR 456-457)
  have hr2 : 2 < r := by linarith
  have hzB : z ∈ zdBall d (r - 2) := show zdNorm z < r - 2 by linarith
  have hv := hK n hn ρ b hb hdisc r hr hr2 l hξ z hzB
  -- `v(z) ≥ ℓ(ℓ/4 - K b log n) > 0` (RR 457)
  have h4K : 4 * K * (b * Real.log n) ≤ C * (b * Real.log n) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (by linarith) (by linarith))
  have hpos : 0 < (r - zdNorm z) ^ 2 / 4 - K * b * (r - zdNorm z) * Real.log n := by
    have h1 : 0 < (r - zdNorm z) / 4 - K * b * Real.log n := by linarith
    have h2 : 0 < r - zdNorm z := by linarith
    have e : (r - zdNorm z) ^ 2 / 4 - K * b * (r - zdNorm z) * Real.log n
        = (r - zdNorm z) * ((r - zdNorm z) / 4 - K * b * Real.log n) := by ring
    rw [e]
    exact mul_pos h2 h1
  exact_mod_cast hpos.trans_le hv

/-- `t.boundeddiscrepancyinner` (RR 467, statement 468-481, proof 484-491), in the form of the frozen statement for the
dimension `d` (with the aggregate read as: a complete sequence of legal moves exists, and the set it leaves occupied contains
the ball): there is `C = C(d)` such that for `n ≥ 2`, stacks `ρ` with `|Disc_ρ(x, y, m)| ≤ b` (`b ≥ 1`) on every edge
and `r = (n/ω_d)^{1/d}`, the aggregate `A^R_n` obtained from `nδ_0` using `ρ` exists and
`𝔹^∙(0, r - C b log n) ⊂ A^R_n`.

The hypothesis `hfn` is `l.idla-fn-quadratic` for this `d`, as in `stackodometer`.

Proof (RR 485-490): a complete sequence of legal moves exists (`exists_isStackAggregate_zd`, RR 181-185); it is
finite and leaves at most one particle at each site, so `eq:freezing-odometer-positive`
(`freezing_odometer_positive`) gives `v_n(z) > 0` on the ball. Hence a move is made at each such site, and a site at
which a legal move is made is occupied in the final aggregate (`one_le_moveList_σ_of_mem`, FILL). -/
theorem boundeddiscrepancyinner (hd : 2 ≤ d)
    (hfn : ∀ η : ℝ, 0 < η → ∃ C : ℝ,
      ∀ n : ℝ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → η < r →
        ∀ f : (Fin d → ℤ) → ℝ,
          (∀ x ∈ zdBall d (r - η), (zd d).laplacian f x = 1 - n * (if x = 0 then 1 else 0)) →
          (∀ x ∈ (zd d).outerBoundary (zdBall d (r - η)), f x = 0) →
            ∀ z ∈ zdBall d (r - η), (r - zdNorm z) ^ 2 / (8 * d) - C ≤ f z) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Stacks (zd d)) (b : ℝ), 1 ≤ b →
      (∀ x y : Fin d → ℤ, (zd d).Adj x y → ∀ m : ℕ, |stackDisc ρ x y m| ≤ b) →
      ∀ r : ℝ, r = pointSourceRadius d n →
        (∃ (A : Set (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v) ∧
        ∀ (A : Set (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v →
          zdBall d (r - C * b * Real.log n) ⊆ A := by
  obtain ⟨C, hC⟩ := freezing_odometer_positive hd hfn
  refine ⟨C, fun n hn ρ b hb hdisc r hr => ⟨?_, ?_⟩⟩
  · -- a complete sequence of legal moves exists (RR 181-185)
    refine exists_isStackAggregate_zd ρ hdisc (fun x => ?_)
      ((Set.finite_singleton (0 : Fin d → ℤ)).subset Pi.support_single_subset)
    rw [Pi.single_apply]
    split_ifs <;> omega
  · -- the occupied set contains the ball (RR 485-490)
    rintro A v ⟨l, hl, hc, rfl, rfl⟩ z hz
    have hv := hC n hn ρ b hb hdisc r hr l (fun x _ => hc x) z hz
    have hzl : z ∈ l := List.mem_toFinset.1 ((odometer_pos_iff l z).1 hv)
    exact le_antisymm (hc z) (one_le_moveList_σ_of_mem ρ z _ l hl (Or.inl hzl))

end LaplacianGrowth.RotorAggregate
