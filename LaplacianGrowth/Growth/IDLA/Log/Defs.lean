import LaplacianGrowth.Growth.IDLA.Weak
import LaplacianGrowth.Potential.PolynomialGrowth

/-!
Logarithmic fluctuations of internal DLA in `Z^d`: the definitions that several parts of the proof share.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLALog

/-! ## Common notation and definitions -/

/-- The discrete ball as a finite set (shorthand only; the ball is the library's `zdBall`). -/
noncomputable abbrev bF (d : ℕ) (R : ℝ) : Finset (Fin d → ℤ) := (PolynomialGrowth.finite_zdBall (d := d) R).toFinset

/-- The sites of the cube of radius `L` at distance less than `h` from its boundary. -/
def logShell (d : ℕ) (L : ℤ) (h : ℕ) : Set (Fin d → ℤ) := {x | (∀ i, |x i| ≤ L) ∧ ∃ i, L - h < |x i|}

/-- The shell `s = (j, h)`: depths `j, …, j + h - 1` in the cube of radius `3k`. -/
def logShellAt (d k : ℕ) (s : ℕ × ℕ) : Set (Fin d → ℤ) := logShell d (3 * k - s.1 : ℤ) s.2

/-- The middle level of the shell `s`. -/
def logMid (d k : ℕ) (s : ℕ × ℕ) : Set (Fin d → ℤ) :=
  {x | (∀ i, |x i| ≤ (3 * k - s.1 : ℤ) - (s.2 / 2 : ℕ)) ∧ ∃ i, |x i| = (3 * k - s.1 : ℤ) - (s.2 / 2 : ℕ)}

open Classical in
/-- The product of the factors of one walk `p` for the shells of the list, taken one after another. -/
noncomputable def logTrials (d k : ℕ) (O : Set (Fin d → ℤ)) : List (ℕ × ℕ) → (ℕ → Fin d → ℤ) → ℝ≥0∞
  | [], _ => 1
  | s :: rest, p =>
    if Digraph.hitTime (logMid d k s) p ≠ ⊤ ∧ Digraph.hitTime (logMid d k s) p ≤ Digraph.hitTime Oᶜ p then
      let q : ℕ → Fin d → ℤ := fun t => p ((Digraph.hitTime (logMid d k s) p).toNat + t)
      if Digraph.hitTime (logShellAt d k s)ᶜ q < Digraph.hitTime (logShellAt d k s \ O) q then
        4 * logTrials d k O rest (fun t => q ((Digraph.hitTime (logShellAt d k s)ᶜ q).toNat + t))
      else 2⁻¹
    else 1

open Classical in
/-- The product over the first `N` particles. -/
noncomputable def logProd (d k : ℕ) (a : ℝ) (O : Set (Fin d → ℤ)) (x : ℕ → Fin d → ℤ) (L : List (ℕ × ℕ)) (N : ℕ)
    (ω : ℕ → ℕ → ℝ) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range N,
    if ∀ s ∈ L, ((releaseRun d O x ω i ∩ logShellAt d k s).ncard : ℝ) ≤ a * (s.2 : ℝ) ^ d then
      logTrials d k (releaseRun d O x ω i) L ((zd d).walkPath (x i) (ω i))
    else 1

/-- The estimate of IL6 for all `h ≥ h₀`. -/
def LogShellBound (d h₀ : ℕ) : Prop :=
  ∀ L : ℤ, ∀ h : ℕ, h₀ ≤ h → ∀ O : Finset (Fin d → ℤ), ↑O ⊆ logShell d L h →
    (O.card : ℝ) ≤ unitBallVolume d / 4 ^ (d + 2) * (h : ℝ) ^ d → ∀ y : Fin d → ℤ,
      (∀ i, |y i| ≤ L - (h / 2 : ℕ)) → (∃ i, |y i| = L - (h / 2 : ℕ)) →
        (driverLaw {ω | exitSite ↑O ((zd d).walkPath y ω) ∉ logShell d L h}).toReal ≤ 1 / 16

variable {d : ℕ}

/-! Abbreviations for the parts of one step of `logTrials`. -/

/-- The path from the first time it is in `A`. -/
noncomputable def logAfter {α : Type*} (A : Set α) (p : ℕ → α) : ℕ → α := fun t => p ((Digraph.hitTime A p).toNat + t)

/-- The trial of the shell `s` takes place. -/
def logReached (d k : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ × ℕ) (p : ℕ → Fin d → ℤ) : Prop :=
  Digraph.hitTime (logMid d k s) p ≠ ⊤ ∧ Digraph.hitTime (logMid d k s) p ≤ Digraph.hitTime Oᶜ p

/-- The trial that starts at time 0 of `q` succeeds. -/
def logSuccess (d k : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ × ℕ) (q : ℕ → Fin d → ℤ) : Prop :=
  Digraph.hitTime (logShellAt d k s)ᶜ q < Digraph.hitTime (logShellAt d k s \ O) q

open Classical in
/-- The factor of one trial, times what `F` gives for the path after it. -/
noncomputable def logStep (d k : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ × ℕ) (F : (ℕ → Fin d → ℤ) → ℝ≥0∞)
    (q : ℕ → Fin d → ℤ) : ℝ≥0∞ :=
  if logSuccess d k O s q then 4 * F (logAfter (logShellAt d k s)ᶜ q) else 2⁻¹

open Classical in
theorem logTrials_cons (k : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ × ℕ) (rest : List (ℕ × ℕ)) (p : ℕ → Fin d → ℤ) :
    logTrials d k O (s :: rest) p =
      if logReached d k O s p then logStep d k O s (logTrials d k O rest) (logAfter (logMid d k s) p) else 1 := by
  simp only [logTrials, logReached, logStep, logSuccess]
  congr

/-- No shell of the list holds more than `a h^d` sites of `O`. -/
def logGate (d k : ℕ) (a : ℝ) (O : Set (Fin d → ℤ)) (L : List (ℕ × ℕ)) : Prop :=
  ∀ s ∈ L, ((O ∩ logShellAt d k s).ncard : ℝ) ≤ a * (s.2 : ℝ) ^ d

end LaplacianGrowth.IDLALog
