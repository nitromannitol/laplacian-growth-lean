import LaplacianGrowth.Growth.IDLA.Log.Defs

/-!
Logarithmic fluctuations of internal DLA in `Z^d`, `d ≥ 2`: the two final statements and the statements of the pieces.

Definitions and `def ... : Prop` only; nothing here is a proof of any of these statements.
The piece IL12 consists of the two final statements.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLALog

/-! ## Final statements -/

/-- `t.idla-log`. -/
def IdlaLogStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ p : ℝ, 0 < p →
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let r := pointSourceRadius d (n : ℝ)
      let m := if d = 2 then K * Real.log r else K * Real.sqrt (Real.log r)
      1 - r ^ (-p) ≤ (walksLaw {ω | zdBall d (r - m) ⊆ ↑(idlaCluster d (fun _ => 0) ω n) ∧
        ↑(idlaCluster d (fun _ => 0) ω n) ⊆ zdBall d (r + m)}).toReal

/-- `c.idla-log-as`. -/
def IdlaLogAsStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂walksLaw, ∀ᶠ n : ℕ in Filter.atTop,
      let r := pointSourceRadius d (n : ℝ)
      let m := if d = 2 then K * Real.log r else K * Real.sqrt (Real.log r)
      zdBall d (r - m) ⊆ ↑(idlaCluster d (fun _ => 0) ω n) ∧ ↑(idlaCluster d (fun _ => 0) ω n) ⊆ zdBall d (r + m)

/-! ## Notation -/

-- the killed Green function of a ball, real valued (notation, not a definition)
local notation "gB[" d "," R "]" => fun x y => ENNReal.toReal (zdKilledGreen d (zdBall d R) x y)

/-! ## IL1. The product over the settling sites -/

def LogProductStatement : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (D : Finset (Fin d → ℤ)), (0 : Fin d → ℤ) ∈ D → ∀ (n : ℕ)
    (f : (Fin d → ℤ) → ℝ), (∀ x ∈ (D : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary ↑D, 0 ≤ f x) → 0 < f 0 →
    ((∀ x ∈ D, (zd d).laplacian f x ≤ 0) →
      ∫⁻ ω, ENNReal.ofReal (∏ i ∈ Finset.range n, f (pausedRunExit d ↑D (fun _ => 0) ω i) / f 0) ∂walksLaw ≤ 1) ∧
    (∀ y ∈ D, (∀ x ∈ D, x ≠ y → (zd d).laplacian f x ≤ 0) →
      ∫⁻ ω, ENNReal.ofReal (if y ∈ pausedRun d ↑D (fun _ => 0) ω n then 0 else
        ∏ i ∈ Finset.range n, f (pausedRunExit d ↑D (fun _ => 0) ω i) / f 0) ∂walksLaw ≤ 1)

/-! ## IL2. Survival in a ball -/

def LogSurvivalStatement : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (R : ℝ), 1 ≤ R → ∀ (z : Fin d → ℤ), z ∈ zdBall d R → ∀ (q : ℕ), 1 ≤ q →
    (driverLaw {ω | (q : ℕ∞) < Digraph.hitTime (zdBall d R)ᶜ ((zd d).walkPath z ω)}).toReal
        ≤ (4 * d + 2) * (R + 1 - zdNorm z) / Real.sqrt q ∧
    (driverLaw {ω | (q : ℕ∞) < Digraph.hitTime (zdBall d R)ᶜ ((zd d).walkPath z ω)}).toReal
        ≤ 3 * R * (R + 1 - zdNorm z) / q

/-! ## IL3. The Green function: maximum and sum of squares -/

def LogGreenStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R → ∀ z ∈ zdBall d R,
    (∀ x, gB[d, R] x z ≤ C * idlaLogFactor d R) ∧
    ∑ y ∈ bF d R, gB[d, R] z y ^ 2 ≤ C * (R + 1 - zdNorm z) ^ 2 * idlaLogFactor d R

/-! ## IL4. The gap lemma -/

def LogGapStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ y ∈ zdBall d (pointSourceRadius d n),
    (pointSourceRadius d n - zdNorm y) ^ 2 / (8 * d) - C ≤
      (n : ℝ) * gB[d, pointSourceRadius d n] 0 y
        - ∑ x ∈ bF d (pointSourceRadius d n), gB[d, pointSourceRadius d n] x y

/-! ## IL5. The inner bound -/

def LogInnerStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 1 ≤ n → 2 ≤ pointSourceRadius d n →
    ∀ D : Finset (Fin d → ℤ), zdBall d (pointSourceRadius d n) ⊆ ↑D → ∀ ρ : ℝ, 0 < ρ →
      (walksLaw {ω | ¬ zdBall d (pointSourceRadius d n - ρ) ⊆ ↑(pausedRun d ↑D (fun _ => 0) ω n)}).toReal
        ≤ C * pointSourceRadius d n ^ d * Real.exp (-(c * ρ ^ 2 / idlaLogFactor d (pointSourceRadius d n)))

/-! ## IL6. One sparse shell -/

def LogShellStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∃ h₀ : ℕ, 1 ≤ h₀ ∧ LogShellBound d h₀

/-! ## IL7. Choice of the shells (no probability) -/

def LogGreedyStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (a : ℝ), 0 < a → ∀ (h₀ : ℕ), 1 ≤ h₀ →
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 1 ≤ k →
      ∀ W : ℕ → ℕ, Antitone W → (W 0 : ℝ) ≤ b * (k : ℝ) ^ d → k ≤ W k →
        ∃ L : List (ℕ × ℕ), (L.Pairwise fun s t => s.1 + s.2 ≤ t.1) ∧
          (∀ s ∈ L, h₀ ≤ s.2 ∧ s.1 + s.2 ≤ k ∧ (W s.1 : ℝ) - W (s.1 + s.2) ≤ a * (s.2 : ℝ) ^ d ∧
            W s.1 ≤ 2 * W (s.1 + s.2)) ∧
          c * (k : ℝ) ^ 2 / idlaLogFactor d k ≤ (L.map fun s => (W s.1 : ℝ)).sum

/-! ## IL8. The product of the trials has mean at most one -/

def LogMeasurableTrialsStatement : Prop :=
  ∀ (d k : ℕ) (O : Set (Fin d → ℤ)) (L : List (ℕ × ℕ)), Measurable (logTrials d k O L)

def LogMeasurableProdStatement : Prop :=
  ∀ (d k : ℕ) (a : ℝ) (O : Set (Fin d → ℤ)) (x : ℕ → Fin d → ℤ) (L : List (ℕ × ℕ)) (N : ℕ),
    Measurable (logProd d k a O x L N)

def LogTrialsStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (h₀ : ℕ), LogShellBound d h₀ → ∀ (k : ℕ) (L : List (ℕ × ℕ)),
    (∀ s ∈ L, h₀ ≤ s.2 ∧ s.1 + s.2 ≤ k) → ∀ (O : Set (Fin d → ℤ)), O.Finite → ∀ (x : ℕ → Fin d → ℤ) (N : ℕ),
      ∫⁻ ω, logProd d k (unitBallVolume d / 4 ^ (d + 2)) O x L N ω ∂walksLaw ≤ 1

/-! ## IL9a. The trials and the settling site -/

open Classical in
def LogLinkStatement : Prop :=
  ∀ (d k : ℕ), 2 ≤ d → ∀ (O : Set (Fin d → ℤ)) (L : List (ℕ × ℕ)),
    (L.Pairwise fun s t => s.1 + s.2 ≤ t.1) → (∀ s ∈ L, 1 ≤ s.2 ∧ s.1 + s.2 ≤ k) →
    ∀ (p : ℕ → Fin d → ℤ), (∀ t, (zd d).Adj (p t) (p (t + 1))) → p 0 ∉ zdCube d 0 (3 * k) → ∀ (t : ℕ),
      Digraph.hitTime Oᶜ p = t →
        (4 : ℝ≥0∞) ^ (L.countP fun s => decide (p t ∈ zdCube d 0 (3 * k - s.1 - s.2))) *
            (if ∃ s ∈ L, p t ∈ logShellAt d k s then 2⁻¹ else 1)
          ≤ logTrials d k O L p

/-! ## IL9. No thin tentacles -/

/-- The estimate of IL9 with the constants `b, c, C`. -/
def LogTentacle (d : ℕ) (b c C : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ O : Set (Fin d → ℤ), O.Finite → Disjoint O ↑(zdCube d 0 (3 * k)) →
    ∀ x : ℕ → Fin d → ℤ, ∀ N : ℕ, (∀ i < N, x i ∉ zdCube d 0 (3 * k)) →
      (walksLaw {ω | ω ∈ IDLA.Weak.visitsCube d 0 O x N k ∧
          ((releaseRun d O x ω N ∩ ↑(zdCube d 0 (3 * k))).ncard : ℝ) ≤ b * (k : ℝ) ^ d}).toReal
        ≤ C * Real.exp (-(c * (k : ℝ) ^ 2 / idlaLogFactor d k))

def LogTentacleStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∃ b c C : ℝ, 0 < b ∧ 0 < c ∧ LogTentacle d b c C

/-! ## IL10. The Green function with its pole beyond `z` -/

def LogPoleStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∃ C₁ C₂ c₃ C₄ m₀ M₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < c₃ ∧ 0 < C₄ ∧ 1 ≤ m₀ ∧ 10 ≤ M₀ ∧
      ∀ r m : ℝ, m₀ ≤ m → M₀ * m ≤ r → ∀ z : Fin d → ℤ, r + m ≤ zdNorm z → zdNorm z < r + m + 1 →
        ∃ w : Fin d → ℤ, w ∈ zdBall d (r + 5 * m) ∧ r + m < zdNorm w ∧
          gB[d, r + 5 * m] 0 w ≤ C₁ * m * r ^ (1 - (d : ℝ)) ∧
          ∑ x ∈ bF d (r + 5 * m), gB[d, r + 5 * m] x w ^ 2 ≤ C₂ * m ^ 2 * idlaLogFactor d r ∧
          (∀ x, zdNorm (x - z) < m / 8 → c₃ * m ^ (2 - (d : ℝ)) ≤ gB[d, r + 5 * m] x w) ∧
          ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ m → unitBallVolume d * r ^ d * gB[d, r + 5 * m] 0 w - C₄ * (ρ + 1) * m
            ≤ ∑ x ∈ bF d (r - ρ), gB[d, r + 5 * m] x w

/-! ## IL11. Coupling, the two events, their bounds -/

def LogNoPauseStatement : Prop :=
  ∀ (d : ℕ) (D : Set (Fin d → ℤ)) (ω : ℕ → ℕ → ℝ) (n : ℕ),
    (∀ i < n, pausedRunExit d D (fun _ => 0) ω i ∈ D) →
      pausedRun d D (fun _ => 0) ω n = idlaCluster d (fun _ => 0) ω n

def LogFirstPauseStatement : Prop :=
  ∀ (d : ℕ) (D : Set (Fin d → ℤ)), (0 : Fin d → ℤ) ∈ D → ∀ (ω : ℕ → ℕ → ℝ) (i : ℕ),
    (∀ j < i, pausedRunExit d D (fun _ => 0) ω j ∈ D) → pausedRunExit d D (fun _ => 0) ω i ∉ D →
      idlaCluster d (fun _ => 0) ω (i + 1)
          = insert (pausedRunExit d D (fun _ => 0) ω i) (pausedRun d D (fun _ => 0) ω i) ∧
        pausedRunExit d D (fun _ => 0) ω i ∈ (zd d).outerBoundary D

/-- `E_{i,z}`: the first pause happens to particle `i`, namely at `z`, and the cluster is thin near `z`. -/
def logThin (d : ℕ) (D : Set (Fin d → ℤ)) (z : Fin d → ℤ) (i : ℕ) (rad bound : ℝ) : Set (ℕ → ℕ → ℝ) :=
  {ω | (∀ j < i, pausedRunExit d D (fun _ => 0) ω j ∈ D) ∧ pausedRunExit d D (fun _ => 0) ω i = z ∧ z ∉ D ∧
    ((↑(idlaCluster d (fun _ => 0) ω (i + 1)) ∩ zdBallAt d z rad).ncard : ℝ) < bound}

/-- `E'_z`: the inner ball is full, the first pause is at `z`, and the cluster is not thin near `z`. -/
def logFull (d : ℕ) (D : Set (Fin d → ℤ)) (z : Fin d → ℤ) (n : ℕ) (inner rad bound : ℝ) : Set (ℕ → ℕ → ℝ) :=
  {ω | zdBall d inner ⊆ ↑(pausedRun d D (fun _ => 0) ω n) ∧ ∃ i < n, (∀ j < i, pausedRunExit d D (fun _ => 0) ω j ∈ D) ∧
    pausedRunExit d D (fun _ => 0) ω i = z ∧ z ∉ D ∧
    bound ≤ ((↑(idlaCluster d (fun _ => 0) ω (i + 1)) ∩ zdBallAt d z rad).ncard : ℝ)}

def LogThinBoundStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (b c C : ℝ), 0 < b → 0 < c → LogTentacle d b c C →
    ∀ (r m : ℝ), 64 * Real.sqrt d ≤ m → m ≤ r → ∀ (z : Fin d → ℤ), r + m ≤ zdNorm z → ∀ (i : ℕ),
      (walksLaw (logThin d (zdBall d (r + m)) z i (m / 8) (b * (64 * Real.sqrt d) ^ (-(d : ℝ)) * m ^ d))).toReal
        ≤ C * Real.exp (-(c / (64 * Real.sqrt d) ^ 2 * m ^ 2 / idlaLogFactor d r))

def LogFullBoundStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (b' : ℝ), 0 < b' →
    ∃ ε c m₁ M₁ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < c ∧ 1 ≤ m₁ ∧ 10 ≤ M₁ ∧ ∀ n : ℕ, ∀ m : ℝ,
      let r := pointSourceRadius d (n : ℝ)
      m₁ ≤ m → M₁ * m ≤ r → ∀ z : Fin d → ℤ, r + m ≤ zdNorm z → zdNorm z < r + m + 1 →
        (walksLaw (logFull d (zdBall d (r + m)) z n (r - ε * m) (m / 8) (b' * m ^ d))).toReal
          ≤ Real.exp (-(c * m ^ 2 / idlaLogFactor d r))

end LaplacianGrowth.IDLALog
