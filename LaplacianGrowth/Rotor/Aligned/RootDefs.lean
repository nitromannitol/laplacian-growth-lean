import LaplacianGrowth.Rotor.Aligned.LongDefs

/-!
# The main steps

The statements between the local estimates and the theorem. The radial error `D` of an aggregate includes a buffer of 100.
-/

namespace AlignedRotor

open LaplacianGrowth Filter Set

/-! ### The radial error -/

/-- What `D` means: the occupied sites and the sites without a departure lie on the right sides of two circles, one of them
within the buffer unless `D = 100`; every site with a departure is occupied. -/
def DeviationBasic : Prop :=
  ∀ G : Agg, (∀ x ∈ G.A, zdNorm x + 100 ≤ G.r + G.D) ∧ (∀ x, G.v x = 0 → G.r + 100 ≤ zdNorm x + G.D) ∧
    (∀ x, 0 < G.v x → x ∈ G.A) ∧
    (G.D = 100 ∨ (∃ x ∈ G.A, zdNorm x + 100 = G.r + G.D) ∨ ∃ x, G.v x = 0 ∧ G.r + 100 = zdNorm x + G.D)

/-- Bounded numbers of particles have a bounded radial error. -/
def SmallNumber : Prop := ∀ N : ℕ, ∃ C : ℝ, ∀ G : Agg, G.n ≤ N → G.D ≤ C

/-- `D⁶ = o(r)`; the logarithmic shape theorem of the library gives more. -/
def DeviationPoly : Prop := ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, ∀ G : Agg, r₀ ≤ G.r → G.D ^ 6 ≤ ε * G.r

/-- For every `n` an aggregate exists. -/
def AggregateExists : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ (A : Set Z2) (v : Z2 → ℕ), Stack.IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v

/-! ### Slopes -/

/-- The bound with a logarithm, `|w(0,h)| ≤ C (D² + h (1 + log (r/h)))` for `0 < h ≤ c r`. -/
def SlopeLog : Prop :=
  ∃ C c D₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ G : Agg, D₀ ≤ G.D → G.D ^ 6 ≤ c * G.r → ∀ y : ℂ, ‖y‖ = G.a →
    ∀ h : ℝ, 0 < h → h ≤ c * G.r → |G.w y 0 h| ≤ C * (G.D ^ 2 + h * (1 + Real.log (G.r / h)))

/-- The error of the affine approximation at scale `s` for the unit normal `ν`: `C s m(s)^(-α)` from `D²` on, and
`C (s + D²)` below. -/
noncomputable def affineError (C : ℝ) (G : Agg) (ν : ℂ) (s : ℝ) : ℝ :=
  if G.D ^ 2 ≤ s then C * s * gain 2 G.r G.D ν s ^ (-(1 / 20000) : ℝ) else C * (s + G.D ^ 2)

/-- **A common affine approximation.** For each `y` on the inner circle there is one stream function `g` such that at
every base point `(t₀, 0)`, scale `s` and on the box `|t| ≤ 4s, s/4 ≤ h ≤ 4s`, `w` is `A h` and `g` is `A t` plus a constant,
with the same slope `A = w(t₀,s)/s`, up to `affineError`. -/
def AffineApproxWith (C c D₀ : ℝ) : Prop :=
  ∀ G : Agg, D₀ ≤ G.D → G.D ^ 6 ≤ c * G.r → ∀ y : ℂ, ‖y‖ = G.a → ∃ g : ℝ → ℝ → ℝ,
    ∀ t₀ s : ℝ, |t₀| ≤ c * G.r → 1 ≤ s → s ≤ c * G.r → ∀ t h t' h' : ℝ, |t| ≤ 4 * s → s / 4 ≤ h → h ≤ 4 * s →
      |t'| ≤ 4 * s → s / 4 ≤ h' → h' ≤ 4 * s →
        |G.w y (t₀ + t) h - G.slope y t₀ s * h| ≤ affineError C G (chart G.a y t₀ 0 / G.a) s ∧
        |(g (t₀ + t) h - G.slope y t₀ s * t) - (g (t₀ + t') h' - G.slope y t₀ s * t')| ≤
          affineError C G (chart G.a y t₀ 0 / G.a) s

def AffineApprox : Prop := ∃ C c D₀ : ℝ, 0 < C ∧ 0 < c ∧ AffineApproxWith C c D₀

/-- **Comparison over a long interval of scales.** On an interval `[lo, hi]` at level `M`, if the slope at `L` is at most
`D`, all slopes between `q^50 lo` and `L` are within `C M^(-α)` of it. -/
def LongIntervalWith (C c D₀ : ℝ) : Prop :=
  ∀ G : Agg, D₀ ≤ G.D → G.D ^ 6 ≤ c * G.r → ∀ y : ℂ, ‖y‖ = G.a → ∀ M lo hi : ℝ,
    Scales G.r G.D (y / G.a) M lo hi → hi ≤ c * G.r → |G.slope y 0 (topHeight M hi)| ≤ G.D →
      ∀ s : ℝ, (100 * M) ^ 50 * lo ≤ s → s ≤ topHeight M hi →
        |G.slope y 0 s - G.slope y 0 (topHeight M hi)| ≤ C * smallness M

/-- The long comparison from the affine approximation; `c` may become smaller. -/
def LongInterval : Prop :=
  ∀ C c D₀ : ℝ, 0 < C → 0 < c → AffineApproxWith C c D₀ →
    ∃ C' c' D₀' : ℝ, 0 < C' ∧ 0 < c' ∧ LongIntervalWith C' c' D₀'

/-- Slopes and streams in the box of a long interval satisfy the hypothesis of the envelope argument. -/
def LongStream : Prop :=
  ∀ C c D₀ : ℝ, 0 < C → 0 < c → AffineApproxWith C c D₀ → ∃ C₀ D₁ : ℝ, 0 < C₀ ∧
    ∀ G : Agg, D₁ ≤ G.D → G.D ^ 6 ≤ c * G.r → ∀ y : ℂ, ‖y‖ = G.a → ∀ M lo hi : ℝ,
      Scales G.r G.D (y / G.a) M lo hi → hi ≤ c * G.r →
        ∃ g, SlopeStream (C₀ * smallness M) (lowHeight M G.D) (topHeight M hi) (G.slope y) g

/-- **Bounded slopes down to small depth.** `|w(0,h)| ≤ C D² + C h (1 + log D)` for `1 ≤ h ≤ D⁶`. -/
def MidDepth : Prop :=
  ∃ C c D₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ G : Agg, D₀ ≤ G.D → G.D ^ 6 ≤ c * G.r → ∀ y : ℂ, ‖y‖ = G.a →
    ∀ h : ℝ, 1 ≤ h → h ≤ G.D ^ 6 → |G.w y 0 h| ≤ C * G.D ^ 2 + C * h * (1 + Real.log G.D)

/-- Summation over the levels: the slopes at all scales from the logarithmic bound at the largest one. -/
def Summation : Prop := SlopeLog → AffineApprox → (∃ C c D₀ : ℝ, 0 < C ∧ 0 < c ∧ LongIntervalWith C c D₀) → MidDepth

/-! ### The limit at the scale of the radial error -/

/-- **Boundary limit.** There is no sequence of aggregates with `D → ∞`, `D/r → 0` and `|w(0,h)| ≤ C D²` at all depths
`D/2 ≤ h ≤ R D`, eventually for every `R`, with one constant `C`. -/
def BoundaryLimit : Prop :=
  ∀ (C : ℝ) (G : ℕ → Agg), Tendsto (fun k => (G k).D) atTop atTop → Tendsto (fun k => (G k).D / (G k).r) atTop (nhds 0) →
    (∀ R : ℝ, ∀ᶠ k in atTop, ∀ y : ℂ, ‖y‖ = (G k).a → ∀ h : ℝ, (G k).D / 2 ≤ h → h ≤ R * (G k).D →
      |(G k).w y 0 h| ≤ C * (G k).D ^ 2) → False

end AlignedRotor
