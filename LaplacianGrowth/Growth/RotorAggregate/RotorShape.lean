import LaplacianGrowth.Growth.RotorAggregate.RotorShapeFreezing
import LaplacianGrowth.Growth.DivisibleScaling.DivSandCirc
import LaplacianGrowth.Divisible.Thorough

/-!
# The rotor aggregate is a ball up to a logarithmic error: `t.rotor-shape`

Book `chapter-rotor-router-single-source.tex` ("RR", pin `65beea4`): the theorem `t.rotor-shape` (label line 511,
statement lines 512-525, `eq:rotor-shape` 519-525) and its proof (lines 528-652), on `ℤ^d = Fin d → ℤ` with the
lattice digraph `zd d`. As in the frozen statement (`Book.Statement.t_rotor_shape`), "every initial rotor configuration
and every rotor mechanism" is `∀ ρ, IsRotorStack ρ`, and the aggregate `A^R_n` is read as follows: a complete
sequence of legal moves from `nδ₀` exists, and the set `A` it leaves occupied lies between the two balls.

* The inner inclusion (RR 529-531), `rotor_shape_inner`: `t.boundeddiscrepancyinner` with `b_ρ = 1`, since a rotor
  stack has discrepancy less than one (`IsRotorStack.abs_stackDisc_le`), and `log n = d log r + O(1)`
  (`log_natCast_le`). `t.boundeddiscrepancyinner` is the hypothesis `hinner`, the body of the frozen statement
  `Book.Statement.t_boundeddiscrepancyinner` at `d`.
* The outer inclusion (RR 531-651), `rotor_shape_outer`: Step 1 freezes the particles on the spheres `∂B_s` for
  `t₀ ≤ s ≤ t₁`, `t₀ = ⌈r + c⌉` (RR 535-547); Step 2 bounds each pile by `C₁ log r`, comparing with the divisible
  sandpile of `t.divsandcirc` (RR 562-611); Step 3 gives `N_{s+1} ≤ (1 - 1/(C₁ log r)) N_s` (RR 625-638), so
  `N_{t₁} = 0` for `t₁ = t₀ + ⌈C₁ log r log n⌉ + 1` (RR 639-648), and the aggregate lies in `B_{t₁}` by
  `c.abelianproperty` (RR 648-651). The steps for one radius are in `RotorShapeFreezing.lean`.
* `rotor_shape`: both inclusions, with the existence of the aggregate (`IsRotorStack.exists_isStackAggregate`), in the
  form of the frozen statement at `d`.
-/

namespace LaplacianGrowth.RotorAggregate

open LaplacianGrowth.Stack Filter

variable {d : ℕ}

/-- RR 530-531, "`log n = d log r + O(1)`": with `r = (n/ω_d)^{1/d}`, `n = ω_d r^d`, so
`log n = log ω_d + d log r ≤ (|log ω_d| + d) log r` when `log r ≥ 1`. -/
theorem log_natCast_le (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r = pointSourceRadius d n) (hlogr : 1 ≤ Real.log r) :
    Real.log n ≤ (|Real.log (unitBallVolume d)| + d) * Real.log r := by
  have hω := GreenContinuum.unitBallVolume_pos d
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hrp : r = pointSourceRadius d n := hr
  have hr0 : 0 < r := hrp ▸ pointSourceRadius_pos d hn0
  have hn_eq : (n : ℝ) = unitBallVolume d * r ^ d := by
    rw [hrp, unitBallVolume_mul_pointSourceRadius_pow hd hn0.le]
  rw [hn_eq, Real.log_mul hω.ne' (pow_ne_zero _ hr0.ne'), Real.log_pow]
  have h1 : Real.log (unitBallVolume d) ≤ |Real.log (unitBallVolume d)| * Real.log r := by
    calc Real.log (unitBallVolume d) ≤ |Real.log (unitBallVolume d)| := le_abs_self _
      _ ≤ |Real.log (unitBallVolume d)| * Real.log r := le_mul_of_one_le_right (abs_nonneg _) hlogr
  linarith

/-- The inner inclusion of `eq:rotor-shape` (RR 529-531): "The inner inclusion follows from
`t.boundeddiscrepancyinner`, because each rotor stack has discrepancy less than one and `log n = d log r + O(1)`".

`hinner` is `t.boundeddiscrepancyinner` at `d` (the body of the frozen `Book.Statement.t_boundeddiscrepancyinner`).
It is applied with `b_ρ = 1`, since `|Disc_ρ| ≤ 1 - 1/(2d) ≤ 1` for a rotor stack (`IsRotorStack.abs_stackDisc_le`);
`r ≥ r₀` gives `n = ω_d r^d ≥ 2`, as `t.boundeddiscrepancyinner` asks, and `log r ≥ 1`, so that
`C log n ≤ |C| (|log ω_d| + d) log r` (`log_natCast_le`). -/
theorem rotor_shape_inner (hd : 2 ≤ d)
    (hinner : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Stacks (zd d)) (b : ℝ), 1 ≤ b →
      (∀ x y : Fin d → ℤ, (zd d).Adj x y → ∀ m : ℕ, |stackDisc ρ x y m| ≤ b) →
      ∀ r : ℝ, r = pointSourceRadius d n →
        (∃ (A : Set (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v) ∧
        ∀ (A : Set (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v →
          zdBall d (r - C * b * Real.log n) ⊆ A) :
    ∃ C r₀ : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → r₀ ≤ r →
      ∀ ρ : Stacks (zd d), IsRotorStack ρ →
        ∀ (A : Set (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v →
          zdBall d (r - C * Real.log r) ⊆ A := by
  obtain ⟨C₀, hC₀⟩ := hinner
  have hd1 : 1 ≤ d := by omega
  have hω := GreenContinuum.unitBallVolume_pos d
  have hev : ∀ᶠ r : ℝ in atTop, Real.exp 1 ≤ r ∧ 2 ≤ unitBallVolume d * r ^ d :=
    (eventually_ge_atTop _).and
      (((tendsto_pow_atTop (by omega : d ≠ 0)).const_mul_atTop hω).eventually (eventually_ge_atTop 2))
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hev
  refine ⟨|C₀| * (|Real.log (unitBallVolume d)| + d), r₀, fun n hn r hr hrr₀ ρ hρ A v hAv => ?_⟩
  obtain ⟨hre, hr2⟩ := hr₀ r hrr₀
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hrp : r = pointSourceRadius d n := hr
  have hn_eq : (n : ℝ) = unitBallVolume d * r ^ d := by
    rw [hrp, unitBallVolume_mul_pointSourceRadius_pow hd1 hn0.le]
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := hn_eq ▸ hr2
    exact_mod_cast this
  have hlogr : 1 ≤ Real.log r := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log r := Real.log_le_log (Real.exp_pos 1) hre
  have hlogn := log_natCast_le hd1 hn hr hlogr
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  -- a rotor stack has discrepancy less than one (RR 530)
  have hdisc : ∀ x y : Fin d → ℤ, (zd d).Adj x y → ∀ m : ℕ, |stackDisc ρ x y m| ≤ 1 := fun x y h m =>
    (hρ.abs_stackDisc_le h m).trans (by
      have : (0 : ℝ) ≤ 1 / (2 * d) := by positivity
      linarith)
  have hsub := (hC₀ n hn2 ρ 1 le_rfl hdisc r hr).2 A v hAv
  refine fun x hx => hsub ?_
  have hx' : zdNorm x < r - |C₀| * (|Real.log (unitBallVolume d)| + d) * Real.log r := hx
  show zdNorm x < r - C₀ * 1 * Real.log n
  have : C₀ * 1 * Real.log n ≤ |C₀| * (|Real.log (unitBallVolume d)| + d) * Real.log r := by
    calc C₀ * 1 * Real.log n ≤ |C₀| * Real.log n := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hlogn0
      _ ≤ |C₀| * ((|Real.log (unitBallVolume d)| + d) * Real.log r) :=
          mul_le_mul_of_nonneg_left hlogn (abs_nonneg _)
      _ = _ := by ring
  linarith

namespace RotorShapeOuter

/-- FILL (used in Steps 1 and 3 of the proof of `t.rotor-shape`): the initial configuration `nδ₀` is nonnegative. -/
theorem init_single_σ_nonneg (n : ℕ) (x : Fin d → ℤ) :
    0 ≤ (StackState.init (Pi.single 0 (n : ℤ)) : StackState (Fin d → ℤ)).σ x := by
  simp only [StackState.init, Pi.single_apply]
  split_ifs <;> omega

/-- Steps 1 and 3 of the proof of `t.rotor-shape`, iterated (`chapter-rotor-router-single-source.tex` at pin `65beea4`,
lines 535-542, 625-638 and "Iterating the last inequality", 640-643). With `L = C₁ log r` and the bound of Step 2 on
the piles as the hypothesis `hpile'` (`N_s ≤ C₁ P_s log r`, line 627), for every `j ≤ k` legal moves at sites of
`B_{t₀+j}` from `nδ₀` reach a configuration `η` with `η ≤ 1` on `B_{t₀+j}` (Step 1, `exists_isLegalSeq_le_one_on`,
lines 537-539) and `N_{t₀+j} ≤ n (1 - 1/L)^j`: for `j = 0`, `N ≤ n`; for the step,
`N_{s+1} ≤ N_s - P_s ≤ (1 - 1/L) N_s` (`frozenParticles_succ_le`, `frozenParticles_le`, lines 633-638). -/
theorem exists_isLegalSeq_frozenParticles_le {ρ : Stacks (zd d)}
    (hdisc : ∀ x y : Fin d → ℤ, (zd d).Adj x y → ∀ m : ℕ, |stackDisc ρ x y m| ≤ 1) (n t₀ k : ℕ) {L : ℝ}
    (hL1 : 1 ≤ L) (hs0 : ∀ j : ℕ, (0 : ℝ) < ((t₀ + j : ℕ) : ℝ))
    (hpile' : ∀ j ≤ k, ∀ l : List (Fin d → ℤ), IsLegalSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l →
      (∀ x ∈ l, x ∈ zdBall d ((t₀ + j : ℕ) : ℝ)) → ∀ y, y ∉ zdBall d ((t₀ + j : ℕ) : ℝ) →
        ((moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ y : ℝ) ≤ L) :
    ∀ j, j ≤ k → ∃ l : List (Fin d → ℤ), IsLegalSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l ∧
        (∀ x ∈ l, x ∈ zdBall d ((t₀ + j : ℕ) : ℝ)) ∧
        (∀ x ∈ zdBall d ((t₀ + j : ℕ) : ℝ), (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ x ≤ 1) ∧
        (frozenParticles d ((t₀ + j : ℕ) : ℝ) (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ : ℝ)
          ≤ n * (1 - 1 / L) ^ j := by
  have hL0 : 0 < L := by linarith
  have hσ₀ : ∀ x, 0 ≤ (StackState.init (Pi.single 0 (n : ℤ)) : StackState (Fin d → ℤ)).σ x :=
    init_single_σ_nonneg n
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨l, hl, hlB, hl1⟩ := exists_isLegalSeq_le_one_on hdisc (zdBallFinset d ((t₀ + 0 : ℕ) : ℝ)) _ _ hσ₀ rfl
    have hlB' : ∀ x ∈ l, x ∈ zdBall d ((t₀ + 0 : ℕ) : ℝ) := fun x hx => mem_zdBallFinset.1 (hlB x hx)
    refine ⟨l, hl, hlB', fun x hx => hl1 x (mem_zdBallFinset.2 hx), ?_⟩
    -- `N_{t₀} ≤ n`
    have e := frozenParticles_eq ρ n (hs0 0) hlB'
    have hnn : 0 ≤ ∑ x ∈ zdBallFinset d ((t₀ + 0 : ℕ) : ℝ),
        (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ x :=
      Finset.sum_nonneg fun x _ => moveList_σ_nonneg ρ hσ₀ hl x
    have : frozenParticles d ((t₀ + 0 : ℕ) : ℝ) (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ
        ≤ (n : ℤ) := by linarith
    rw [pow_zero, mul_one]
    exact_mod_cast this
  | succ j ih =>
    intro hj
    obtain ⟨l, hl, hlB, hl1, hN⟩ := ih (by omega)
    have hcast : ((t₀ + (j + 1) : ℕ) : ℝ) = ((t₀ + j : ℕ) : ℝ) + 1 := by push_cast; ring
    -- Step 1 at the radius `s + 1` (RR 538-542, 627-628)
    obtain ⟨l', hl', hl'B, hl'1⟩ := exists_isLegalSeq_le_one_on hdisc (zdBallFinset d ((t₀ + (j + 1) : ℕ) : ℝ)) _
      (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l) (moveList_σ_nonneg ρ hσ₀ hl) rfl
    have hl'B' : ∀ x ∈ l', x ∈ zdBall d (((t₀ + j : ℕ) : ℝ) + 1) := fun x hx => by
      rw [← hcast]
      exact mem_zdBallFinset.1 (hl'B x hx)
    refine ⟨l ++ l', (isLegalSeq_append ρ _ l l').2 ⟨hl, hl'⟩, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · rcases List.mem_append.1 hx with h | h
      · have h' : zdNorm x < ((t₀ + j : ℕ) : ℝ) := hlB x h
        show zdNorm x < ((t₀ + (j + 1) : ℕ) : ℝ)
        rw [hcast]
        linarith
      · exact mem_zdBallFinset.1 (hl'B x h)
    · rw [moveList_append]
      exact hl'1 x (mem_zdBallFinset.2 hx)
    -- Step 3 (RR 633-635) and Step 2 (RR 626-627)
    have h3 := frozenParticles_succ_le ρ n (hs0 j) hl hlB rfl hl1 hl' hl'B' rfl
    have h2 := frozenParticles_le ρ n hl rfl (hpile' j (by omega) l hl hlB)
    rw [hcast]
    have h3' : (frozenParticles d (((t₀ + j : ℕ) : ℝ) + 1)
          (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) (l ++ l')).σ : ℝ)
        ≤ frozenParticles d ((t₀ + j : ℕ) : ℝ) (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ
          - frozenPiles d ((t₀ + j : ℕ) : ℝ) (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ := by
      exact_mod_cast h3
    have hdivL : (frozenParticles d ((t₀ + j : ℕ) : ℝ)
          (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ : ℝ) / L
        ≤ frozenPiles d ((t₀ + j : ℕ) : ℝ) (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ := by
      rw [div_le_iff₀ hL0]
      exact h2
    have hfac : 0 ≤ 1 - 1 / L := by
      rw [sub_nonneg, div_le_one hL0]
      exact hL1
    -- `N_{s+1} ≤ N_s - P_s ≤ (1 - 1/(C₁ log r)) N_s` (RR 633-638)
    calc _ ≤ (frozenParticles d ((t₀ + j : ℕ) : ℝ)
            (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ : ℝ) * (1 - 1 / L) := by
          have e : (frozenParticles d ((t₀ + j : ℕ) : ℝ)
              (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ : ℝ) * (1 - 1 / L)
              = frozenParticles d ((t₀ + j : ℕ) : ℝ) (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ
                - (frozenParticles d ((t₀ + j : ℕ) : ℝ)
                  (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ : ℝ) / L := by ring
          rw [e]
          linarith
      _ ≤ n * (1 - 1 / L) ^ j * (1 - 1 / L) := mul_le_mul_of_nonneg_right hN hfac
      _ = n * (1 - 1 / L) ^ (j + 1) := by ring

/-- The end of Step 3 of the proof of `t.rotor-shape` (`chapter-rotor-router-single-source.tex` at pin `65beea4`,
lines 641-650). With `L = C₁ log r` and `k > L log n` (line 639), if legal moves at sites of `B_{t₁}`, `t₁ = t₀ + k`,
from `nδ₀` reach a configuration with at most one particle at each site of `B_{t₁}` and
`N_{t₁} ≤ n (1 - 1/L)^k`, then `N_{t₁} ≤ n e^{-k/L} < 1` (lines 641-646), so `N_{t₁} = 0` (line 648), every site has
at most one particle, the moves form a complete sequence of legal moves (lines 648-649), and by `c.abelianproperty`
(`IsStackAggregate.unique`) `A^R_n` is the set it leaves occupied, so `A^R_n ⊂ B_{t₁}` (lines 649-650). -/
theorem subset_zdBall_of_frozenParticles_le {ρ : Stacks (zd d)} {n : ℕ} (hn0 : (0 : ℝ) < n) {L : ℝ} (hL1 : 1 ≤ L)
    (t₀ k : ℕ) (hs0 : ∀ j : ℕ, (0 : ℝ) < ((t₀ + j : ℕ) : ℝ)) (hk1 : L * Real.log n < k)
    {l : List (Fin d → ℤ)} (hl : IsLegalSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l)
    (hlB : ∀ x ∈ l, x ∈ zdBall d ((t₀ + k : ℕ) : ℝ))
    (hl1 : ∀ x ∈ zdBall d ((t₀ + k : ℕ) : ℝ), (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ x ≤ 1)
    (hN : (frozenParticles d ((t₀ + k : ℕ) : ℝ) (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ : ℝ) ≤ n * (1 - 1 / L) ^ k)
    {A : Set (Fin d → ℤ)} {v : (Fin d → ℤ) → ℕ} (hAv : IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v) :
    A ⊆ zdBall d ((t₀ + k : ℕ) : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hσ₀ : ∀ x, 0 ≤ (StackState.init (Pi.single 0 (n : ℤ)) : StackState (Fin d → ℤ)).σ x :=
    init_single_σ_nonneg n
  have hfac : 0 ≤ 1 - 1 / L := by
    rw [sub_nonneg, div_le_one hL0]
    exact hL1
  have hexp : (1 - 1 / L) ^ k ≤ Real.exp (k * -(1 / L)) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ hfac ?_ k
    have := Real.add_one_le_exp (-(1 / L))
    linarith
  have hlt : (k : ℝ) * -(1 / L) < -Real.log n := by
    have : Real.log n < k / L := by
      rw [lt_div_iff₀ hL0]
      linarith
    have e : (k : ℝ) * -(1 / L) = -(k / L) := by ring
    rw [e]
    linarith
  have hN1 : (frozenParticles d ((t₀ + k : ℕ) : ℝ) (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ : ℝ)
      < 1 := by
    have h1 : Real.exp (k * -(1 / L)) < (n : ℝ)⁻¹ := by
      rw [← Real.exp_log hn0, ← Real.exp_neg]
      exact Real.exp_lt_exp.2 hlt
    calc _ ≤ n * (1 - 1 / L) ^ k := hN
      _ ≤ n * Real.exp (k * -(1 / L)) := mul_le_mul_of_nonneg_left hexp hn0.le
      _ < n * (n : ℝ)⁻¹ := mul_lt_mul_of_pos_left h1 hn0
      _ = 1 := mul_inv_cancel₀ hn0.ne'
  have hη0 : ∀ x, 0 ≤ (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ x :=
    fun x => moveList_σ_nonneg ρ hσ₀ hl x
  have hN0 : frozenParticles d ((t₀ + k : ℕ) : ℝ) (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ = 0 := by
    have h1 : frozenParticles d ((t₀ + k : ℕ) : ℝ) (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ < 1 := by
      exact_mod_cast hN1
    have h0 : 0 ≤ frozenParticles d ((t₀ + k : ℕ) : ℝ) (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ :=
      Finset.sum_nonneg fun x _ => hη0 x
    omega
  -- every particle lies in `B_{t₁}` (RR 648)
  have hout : ∀ x, x ∉ zdBall d ((t₀ + k : ℕ) : ℝ) →
      (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ x = 0 := by
    intro x hx
    by_contra hne
    have hb := mem_outerBoundary_of_moveList_σ_ne_zero ρ n (hs0 k) hlB hx hne
    have hmem : x ∈ zdBallFinset d (((t₀ + k : ℕ) : ℝ) + 1) \ zdBallFinset d ((t₀ + k : ℕ) : ℝ) :=
      Finset.mem_sdiff.2 ⟨mem_zdBallFinset.2 (outerBoundary_zdBall_subset hb), fun h => hx (mem_zdBallFinset.1 h)⟩
    exact hne ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => hη0 x).1 hN0 x hmem)
  -- the moves form a complete sequence of legal moves (RR 648-650)
  have hc : IsCompleteSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l := fun x => by
    by_cases hx : x ∈ zdBall d ((t₀ + k : ℕ) : ℝ)
    · exact hl1 x hx
    · rw [hout x hx]
      exact zero_le_one
  have hagg : IsStackAggregate ρ (Pi.single 0 (n : ℤ))
      {x | (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ x = 1} (odometer l) := ⟨l, hl, hc, rfl, rfl⟩
  obtain ⟨hA, -⟩ := hAv.unique hagg
  rw [hA]
  intro x hx
  by_contra h
  have : (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ x = 1 := hx
  rw [hout x h] at this
  exact zero_ne_one this

end RotorShapeOuter

/-- The divisible sandpile from `nδ₀` (RR 563-566), from `t.divsandcirc` (i) and `l.odom-support` (i)
(`DivisibleScaling.divsandcirc`): there is `c > 0` such that for `n > 0` and `r = r_n` the odometer `u` of a thorough
toppling sequence is nonnegative, finitely supported, vanishes outside `B_{r+c}`, and the final configuration
`σ = nδ₀ + Δu` is at most `1`. -/
theorem exists_divisible_odometer (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (0 : ℝ) < n → ∀ r : ℝ,
    pointSourceRadius d n = r → ∃ u : (Fin d → ℤ) → ℝ, (∀ x, 0 ≤ u x) ∧ (Function.support u).Finite ∧
      (∀ x, (Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x + (zd d).laplacian u x ≤ 1) ∧
      (∀ y, y ∉ zdBall d (r + c) → u y = 0) := by
  obtain ⟨c, hc0, _Cdz, hdsc⟩ := DivisibleScaling.divsandcirc hd
  obtain ⟨w, hw⟩ := Digraph.exists_isThorough (V := Fin d → ℤ)
  refine ⟨c, hc0, fun n hn0 r hrp => ?_⟩
  obtain ⟨hdiv1, ⟨-, hdiv2, hdiv3⟩, -⟩ := hdsc n hn0 w hw
  obtain ⟨u, hu⟩ : ∃ u : (Fin d → ℤ) → ℝ,
      u = fun x => ((zd d).divOdometerLim (Pi.single 0 (n : ℝ)) w x).toReal := ⟨_, rfl⟩
  have hu0 : ∀ x, 0 ≤ u x := fun x => by rw [hu]; exact ENNReal.toReal_nonneg
  have hupos : ∀ x, u x ≠ 0 → x ∈ zdBall d (r + c) := fun x hx => by
    have hpos : 0 < (zd d).divOdometerLim (Pi.single 0 (n : ℝ)) w x := by
      rw [pos_iff_ne_zero]
      intro h
      apply hx
      rw [hu]
      simp [h]
    have := hdiv3 (hdiv2 hpos)
    rwa [hrp] at this
  have hufin : (Function.support u).Finite :=
    (PolynomialGrowth.finite_zdBall (r + c)).subset fun x hx => hupos x hx
  have hσ : ∀ x, (Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x + (zd d).laplacian u x ≤ 1 := fun x => by
    rw [hu]
    exact (hdiv1 x).2.2
  have huy : ∀ y, y ∉ zdBall d (r + c) → u y = 0 := fun y hy => by
    by_contra h
    exact hy (hupos y h)
  exact ⟨u, hu0, hufin, hσ, huy⟩

/-- The outer inclusion of `eq:rotor-shape` (RR 531-651): there are `C = C(d)` and `r₀ = r₀(d)` such that for `n ≥ 1`,
`r = (n/ω_d)^{1/d} ≥ r₀` and every rotor stack `ρ`, the aggregate `A^R_n` lies in `𝔹^∙(0, r + C (log r)²)`.

Proof, following RR 535-651. Let `c` be the constant of `t.divsandcirc` (`DivisibleScaling.divsandcirc`), `u` and
`σ = nδ₀ + Δu` the odometer and the final configuration of the divisible sandpile from `nδ₀`: `u ≥ 0`, `u` vanishes
outside `B_{r+c}`, and `σ ≤ 1` (RR 563-566, `exists_divisible_odometer`). Let `C₁` be the constant of Step 2 (`frozen_pile_le`),
`t₀ = ⌈r + c⌉` (RR 537), `k = ⌈C₁ log r log n⌉ + 1` and `t₁ = t₀ + k ≤ r + C(log r)² ≤ 2r` (RR 639-640, 651; FILL: the
arithmetic of "`r` is large", with `log n ≤ (|log ω_d| + d) log r` and `(log r)²/r → 0`). By induction on `j ≤ k`,
legal moves at sites of `B_{t₀+j}` reach a configuration `η` with `η ≤ 1` on `B_{t₀+j}` (Step 1,
`exists_isLegalSeq_le_one_on`, RR 538-542) and `N_{t₀+j} ≤ n (1 - 1/(C₁ log r))^j`: for `j = 0`, `N ≤ n`; for the
step, `N_{s+1} ≤ N_s - P_s ≤ (1 - 1/(C₁ log r)) N_s` (Steps 2 and 3, `frozenParticles_le`,
`frozenParticles_succ_le`, RR 627-638). Then `N_{t₁} ≤ n e^{-k/(C₁ log r)} < 1`, so `N_{t₁} = 0` (RR 641-648), every
site has at most one particle, the moves form a complete sequence of legal moves (RR 648-649), and by
`c.abelianproperty` (`IsStackAggregate.unique`) `A^R_n` is the set it leaves occupied, contained in `B_{t₁}`
(RR 649-650). -/
theorem rotor_shape_outer (hd : 2 ≤ d) : ∃ C r₀ : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∀ r : ℝ, r = pointSourceRadius d n → r₀ ≤ r →
    ∀ ρ : Stacks (zd d), IsRotorStack ρ →
      ∀ (A : Set (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v →
        A ⊆ zdBall d (r + C * Real.log r ^ 2) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c, hc0, hdiv⟩ := exists_divisible_odometer hd
  obtain ⟨C₁, hC₁, hpile⟩ := frozen_pile_le hd
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |Real.log (unitBallVolume d)| + d := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨Cout, hCout⟩ : ∃ C : ℝ, C = c + 3 + C₁ * D := ⟨_, rfl⟩
  have hCout0 : 0 < Cout := by rw [hCout]; positivity
  -- "`r` is large" (RR 533)
  have hev : ∀ᶠ r : ℝ in atTop, Real.exp 1 ≤ r ∧ 3 ≤ r ∧ Cout * Real.log r ^ 2 ≤ r := by
    refine (eventually_ge_atTop _).and ((eventually_ge_atTop _).and ?_)
    have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < Cout⁻¹ by positivity)
    filter_upwards [h, eventually_ge_atTop 0] with r hr hr0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (by positivity), abs_of_nonneg hr0] at hr
    calc Cout * Real.log r ^ 2 ≤ Cout * (Cout⁻¹ * r) := mul_le_mul_of_nonneg_left hr hCout0.le
      _ = r := by field_simp
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hev
  refine ⟨Cout, r₀, fun n hn r hr hrr₀ ρ hρ A v hAv => ?_⟩
  obtain ⟨hre, hr3, hrC⟩ := hr₀ r hrr₀
  have hlogr : 1 ≤ Real.log r := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log r := Real.log_le_log (Real.exp_pos 1) hre
  have hr2 : 2 * r + 2 ≤ r ^ 2 := by nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hlogn : Real.log n ≤ D * Real.log r := hD ▸ log_natCast_le hd1 hn hr hlogr
  -- a rotor stack has discrepancy less than one (RR 586)
  have hdisc : ∀ x y : Fin d → ℤ, (zd d).Adj x y → ∀ m : ℕ, |stackDisc ρ x y m| ≤ 1 := fun x y h m =>
    (hρ.abs_stackDisc_le h m).trans (by
      have : (0 : ℝ) ≤ 1 / (2 * d) := by positivity
      linarith)
  -- the divisible sandpile from `nδ₀` (RR 563-566): `exists_divisible_odometer`
  obtain ⟨u, hu0, hufin, hσ, huy⟩ := hdiv n hn0 r hr.symm
  -- the constants of Step 3 (RR 639-640)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = C₁ * Real.log r := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL]; nlinarith
  have hL0 : 0 < L := by linarith
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℕ, t₀ = ⌈r + c⌉₊ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈L * Real.log n⌉₊ + 1 := ⟨_, rfl⟩
  have ht₀1 : r + c ≤ t₀ := ht₀ ▸ Nat.le_ceil _
  have ht₀2 : (t₀ : ℝ) < r + c + 1 := ht₀ ▸ Nat.ceil_lt_add_one (by linarith)
  have hLn0 : 0 ≤ L * Real.log n := mul_nonneg hL0.le hlogn0
  have hk1 : L * Real.log n < k := by
    rw [hk]
    push_cast
    linarith [Nat.le_ceil (L * Real.log n)]
  have hk2 : (k : ℝ) < L * Real.log n + 2 := by
    rw [hk]
    push_cast
    linarith [Nat.ceil_lt_add_one hLn0]
  -- `t₁ = t₀ + k ≤ r + C (log r)² ≤ 2r` (RR 640, 651)
  have ht₁ : ((t₀ + k : ℕ) : ℝ) ≤ r + Cout * Real.log r ^ 2 := by
    push_cast
    have h1 : L * Real.log n ≤ C₁ * D * Real.log r ^ 2 := by
      calc L * Real.log n = C₁ * Real.log r * Real.log n := by rw [hL]
        _ ≤ C₁ * Real.log r * (D * Real.log r) := mul_le_mul_of_nonneg_left hlogn (by positivity)
        _ = C₁ * D * Real.log r ^ 2 := by ring
    have h2 : c + 3 ≤ (c + 3) * Real.log r ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
    rw [hCout]
    nlinarith
  have ht₁2 : ((t₀ + k : ℕ) : ℝ) ≤ 2 * r := by linarith
  have hs0 : ∀ j : ℕ, (0 : ℝ) < ((t₀ + j : ℕ) : ℝ) := fun j => by
    push_cast
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  -- Step 2 at the radius `s = t₀ + j` (RR 562-611)
  have hpile' : ∀ j ≤ k, ∀ l : List (Fin d → ℤ), IsLegalSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l →
      (∀ x ∈ l, x ∈ zdBall d ((t₀ + j : ℕ) : ℝ)) → ∀ y, y ∉ zdBall d ((t₀ + j : ℕ) : ℝ) →
        ((moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ y : ℝ) ≤ L := by
    intro j hj l hl hlB y hy
    have hsr : ((t₀ + j : ℕ) : ℝ) ≤ 2 * r := by
      have : ((t₀ + j : ℕ) : ℝ) ≤ ((t₀ + k : ℕ) : ℝ) := by exact_mod_cast (by omega : t₀ + j ≤ t₀ + k)
      linarith
    have hyc : y ∉ zdBall d (r + c) := fun h => hy (by
      have h' : zdNorm y < r + c := h
      show zdNorm y < ((t₀ + j : ℕ) : ℝ)
      push_cast
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith)
    rw [hL]
    exact hpile ρ hdisc n u hu0 hufin hσ r _ hlogr hr2 (hs0 j) hsr l hl hlB y hy (huy y hyc)
  -- Steps 1-3, iterated (RR 535-542, 625-643): `RotorShapeOuter.exists_isLegalSeq_frozenParticles_le`
  obtain ⟨l, hl, hlB, hl1, hN⟩ :=
    RotorShapeOuter.exists_isLegalSeq_frozenParticles_le hdisc n t₀ k hL1 hs0 hpile' k le_rfl
  -- `N_{t₁} = 0` and `A^R_n ⊂ B_{t₁}` (RR 641-650): `RotorShapeOuter.subset_zdBall_of_frozenParticles_le`
  intro x hx
  have hxB' : zdNorm x < ((t₀ + k : ℕ) : ℝ) :=
    RotorShapeOuter.subset_zdBall_of_frozenParticles_le hn0 hL1 t₀ k hs0 hk1 hl hlB hl1 hN hAv hx
  show zdNorm x < r + Cout * Real.log r ^ 2
  linarith

/-- `t.rotor-shape` (RR 511, statement 512-525, proof 528-652), in the form of the frozen statement for the dimension
`d` (`Book.Statement.t_rotor_shape`): there are `C = C(d)` and `r₀ = r₀(d)` such that for `n ≥ 1`, `r = (n/ω_d)^{1/d}`
with `r ≥ r₀`, and every rotor stack `ρ` (every initial rotor configuration and every rotor mechanism), the rotor
aggregate `A^R_n` from `nδ₀` exists and `𝔹^∙(0, r - C log r) ⊂ A^R_n ⊂ 𝔹^∙(0, r + C (log r)²)`.

`hinner` is `t.boundeddiscrepancyinner` at `d` (the body of the frozen `Book.Statement.t_boundeddiscrepancyinner`).
The aggregate exists because rotor aggregation ends (`IsRotorStack.exists_isStackAggregate`, RR 15-20); the inner
inclusion is `rotor_shape_inner` (RR 529-531) and the outer one `rotor_shape_outer` (RR 531-651), with the larger of the
two constants and of the two radii (and `r₀ ≥ 1`, so that `log r ≥ 0`). -/
theorem rotor_shape (hd : 2 ≤ d)
    (hinner : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Stacks (zd d)) (b : ℝ), 1 ≤ b →
      (∀ x y : Fin d → ℤ, (zd d).Adj x y → ∀ m : ℕ, |stackDisc ρ x y m| ≤ b) →
      ∀ r : ℝ, r = pointSourceRadius d n →
        (∃ (A : Set (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v) ∧
        ∀ (A : Set (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v →
          zdBall d (r - C * b * Real.log n) ⊆ A) :
    ∃ C r₀ : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∀ r : ℝ, r = pointSourceRadius d n → r₀ ≤ r →
      ∀ ρ : Stacks (zd d), IsRotorStack ρ →
        (∃ (A : Set (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v) ∧
        ∀ (A : Set (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v →
          zdBall d (r - C * Real.log r) ⊆ A ∧ A ⊆ zdBall d (r + C * Real.log r ^ 2) := by
  obtain ⟨C₁, r₁, h₁⟩ := rotor_shape_inner hd hinner
  obtain ⟨C₂, r₂, h₂⟩ := rotor_shape_outer hd
  refine ⟨max C₁ C₂, max (max r₁ r₂) 1, fun n hn r hr hr₀ ρ hρ => ⟨?_, fun A v hAv => ⟨?_, ?_⟩⟩⟩
  · refine hρ.exists_isStackAggregate (fun x => ?_)
      ((Set.finite_singleton (0 : Fin d → ℤ)).subset Pi.support_single_subset)
    rw [Pi.single_apply]
    split_ifs <;> omega
  · have hlog : 0 ≤ Real.log r := Real.log_nonneg (le_trans (le_max_right _ _) hr₀)
    refine fun x hx => h₁ n hn r hr (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr₀) ρ hρ A v hAv ?_
    have hx' : zdNorm x < r - max C₁ C₂ * Real.log r := hx
    show zdNorm x < r - C₁ * Real.log r
    have : C₁ * Real.log r ≤ max C₁ C₂ * Real.log r := mul_le_mul_of_nonneg_right (le_max_left _ _) hlog
    linarith
  · refine fun x hx => ?_
    have hx' : zdNorm x < r + C₂ * Real.log r ^ 2 :=
      h₂ n hn r hr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr₀) ρ hρ A v hAv hx
    show zdNorm x < r + max C₁ C₂ * Real.log r ^ 2
    have : C₂ * Real.log r ^ 2 ≤ max C₁ C₂ * Real.log r ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    linarith

end LaplacianGrowth.RotorAggregate
