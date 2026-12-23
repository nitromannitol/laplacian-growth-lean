import LaplacianGrowth.Rotor.Aligned.Defs

/-!
# The parts of the comparison over a long interval of scales

Each part is a statement about numbers, plane curves or lattice sets; none mentions an aggregate.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory

/-! ### Cylinders -/

/-- The unit normal `e = i τ / |τ|` of an integer tangent `τ`. -/
noncomputable def normal (τ : Z2) : ℂ := Complex.I * toC τ / (‖toC τ‖ : ℂ)

/-- The height `h₀(z) = e · (z - x₀)`. -/
noncomputable def height (e x₀ z : ℂ) : ℝ := (starRingEnd ℂ e * (z - x₀)).re

/-- `Q(h) = h²/2 + σ h`. -/
noncomputable def quad (σ h : ℝ) : ℝ := h ^ 2 / 2 + σ * h

/-- A periodic solution of `inflow v = 1` in the slab `|h₀| < H` with the data `4 ⌊Q(h₀)⌋` outside and no cycle of top
arrows in the slab. -/
def IsSlabSolution (τ : Z2) (x₀ : ℂ) (σ H : ℝ) (v : Z2 → ℤ) : Prop :=
  (∀ x, v (x + τ) = v x) ∧
  (∀ x, |height (normal τ) x₀ (toC x)| < H → inflow v x = 1) ∧
  (∀ x, H ≤ |height (normal τ) x₀ (toC x)| → v x = 4 * ⌊quad σ (height (normal τ) x₀ (toC x))⌋) ∧
  AcyclicOn v {x | |height (normal τ) x₀ (toC x)| < H}

/-- Construction in the cylinder lemma: such solutions exist for every primitive tangent. -/
def SlabSolutionExists : Prop :=
  ∀ (τ : Z2), Int.gcd (τ 0) (τ 1) = 1 → ∀ (x₀ : ℂ) (σ H : ℝ), 0 < H → ∃ v, IsSlabSolution τ x₀ σ H v

/-- **Cylinder lemma.** The constant does not depend on the direction, on `x₀`, `σ` or `L`. -/
def CylinderLemma : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (τ : Z2), Int.gcd (τ 0) (τ 1) = 1 → ∀ (x₀ : ℂ) (σ L : ℝ), 0 < L → ∃ v : Z2 → ℤ,
    (∀ x, |height (normal τ) x₀ (toC x)| ≤ L → inflow v x = 1) ∧
    AcyclicOn v {x | |height (normal τ) x₀ (toC x)| ≤ L} ∧
    ∀ x, |height (normal τ) x₀ (toC x)| ≤ L →
      |(v x : ℝ) / 4 - quad σ (height (normal τ) x₀ (toC x))| ≤
        C * (zdNorm τ ^ 10 + zdNorm τ ^ (-(1 / 2) : ℝ) * |height (normal τ) x₀ (toC x)|)

/-! ### The numbers of a long interval -/

/-- An interval `[lo, hi]` of scales, long against the level, on which the gain lies between `M` and `2 M`. -/
structure Scales (r D : ℝ) (ν : ℂ) (M lo hi : ℝ) : Prop where
  unit : ‖ν‖ = 1
  one_le : 1 ≤ M
  lo_ge : D ^ 6 ≤ lo
  long : (100 * M) ^ 100 * lo ≤ hi
  level : ∀ s ∈ Icc lo hi, M ≤ gain 6 r D ν s ∧ gain 6 r D ν s ≤ 2 * M

/-- `L = T / q^10` with `T = hi/8`, `q = 100 M`. -/
noncomputable def topHeight (M hi : ℝ) : ℝ := hi / 8 / (100 * M) ^ 10

/-- `b₀ = q^20 D²`. -/
noncomputable def lowHeight (M D : ℝ) : ℝ := (100 * M) ^ 20 * D ^ 2

/-- `ε = M^(-α)` with `α = 1/20000`. -/
noncomputable def smallness (M : ℝ) : ℝ := M ^ (-(1 / 20000) : ℝ)

/-- **One rational direction.** The normal at the base point is close to a rational one with primitive tangent of length
between `M/2` and `2M`, and at the lower scales the gain is at least `c M` for all nearby normals. -/
def RationalDirection : Prop :=
  ∃ C c D₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ (r D : ℝ) (ν : ℂ) (M lo hi : ℝ), D₀ ≤ D → Scales r D ν M lo hi →
    ∃ τ : Z2, Int.gcd (τ 0) (τ 1) = 1 ∧ M / 2 ≤ zdNorm τ ∧ zdNorm τ ≤ 2 * M ∧
      ‖normal τ + ν‖ ≤ C * M / (hi / 8) ∧
      ∀ ν' : ℂ, ‖ν'‖ = 1 → ‖ν' - ν‖ ≤ 4 * topHeight M hi / r → ∀ h, lowHeight M D / 4 ≤ h → h ≤ topHeight M hi →
        c * M ≤ gain 2 r D ν' h

/-- **The model in the chart.** With `e` near `-ν`, base point `y = a ν` and `σ` within `2D` of `2D`, the quadratic of the
cylinder plus `(2D)²/2` is `P + (σ - 2D) h` up to `C ε h`. The constant does not depend on `σ`. -/
def ModelGeometry : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ C D₀ : ℝ, 0 < C ∧ ∀ (r D : ℝ) (ν : ℂ) (M lo hi : ℝ), D₀ ≤ D → Scales r D ν M lo hi →
    ∀ e : ℂ, ‖e‖ = 1 → ‖e + ν‖ ≤ C₀ * M / (hi / 8) → ∀ σ : ℝ, |σ - 2 * D| ≤ 2 * D →
      ∀ t h : ℝ, |t| ≤ topHeight M hi + 10 → lowHeight M D - 10 ≤ h → h ≤ topHeight M hi + 10 →
        |quad σ (height e ((r - 2 * D : ℝ) * ν) (chart (r - 2 * D) ((r - 2 * D : ℝ) * ν) t h)) + 2 * D ^ 2 -
            radial r (chart (r - 2 * D) ((r - 2 * D : ℝ) * ν) t h) - (σ - 2 * D) * h| ≤ C * smallness M * h

/-! ### The upper envelope of cones -/

/-- The value at `u` of the cone with apex `p = (t_i, h_i)`. -/
noncomputable def cone (p : ℝ × ℝ) (u : ℝ) : ℝ := p.2 - |u - p.1|

/-- **Logarithmic loss along the envelope.** A choice of a maximizing cone at every point for which the integral of
`log (h_{i(u)} / H(u))` is at most `4 L`. -/
def EnvelopeLog : Prop :=
  ∀ (F : Finset (ℝ × ℝ)) (L c d : ℝ), (∀ p ∈ F, |p.1| ≤ L ∧ 0 < p.2 ∧ p.2 ≤ L) → -L ≤ c → c ≤ d → d ≤ L →
    (∀ u ∈ Icc c d, ∃ p ∈ F, 0 < cone p u) → ∃ i : ℝ → ℝ × ℝ,
      (∀ u ∈ Icc c d, i u ∈ F ∧ ∀ p ∈ F, cone p u ≤ cone (i u) u) ∧
      IntervalIntegrable (fun u => Real.log ((i u).2 / cone (i u) u)) volume c d ∧
      ∫ u in c..d, Real.log ((i u).2 / cone (i u) u) ≤ 4 * L

/-- Slopes `A` and stream `g` with errors `K` and `K h` at all heights `b/4 ≤ h ≤ L`. -/
def SlopeStream (K b L : ℝ) (A g : ℝ → ℝ → ℝ) : Prop :=
  ∀ t h t' h' : ℝ, |t| ≤ 2 * L → b / 4 ≤ h → h ≤ L → |t' - t| ≤ 4 * h → h / 4 ≤ h' → h' ≤ 4 * h →
    |A t' h' - A t h| ≤ K ∧ |g t' h' - g t h - A t h * (t' - t)| ≤ K * h

/-- **A large slope on one side is impossible.** `J` depends only on the constant in the slope and stream errors. -/
def EnvelopeImpossible : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ J : ℝ, 0 < J ∧ ∀ (ε b L : ℝ) (A g : ℝ → ℝ → ℝ), 0 < ε → 20 ≤ b → b ≤ L →
    SlopeStream (C₀ * ε) b L A g → ∀ ω : ℝ, (ω = 1 ∨ ω = -1) → ∀ F : Finset (ℝ × ℝ),
      (∀ p ∈ F, |p.1| ≤ L ∧ b ≤ p.2 ∧ p.2 ≤ L ∧ J * ε ≤ ω * (A p.1 p.2 - A 0 L)) → ∀ c : ℝ, -L ≤ c → c + L / 2 ≤ L →
        (∀ t ∈ Icc c (c + L / 2), ∃ p ∈ F, |t - p.1| ≤ 10) → False

/-! ### Leaving a region through a side -/

/-- **Side exit.** Let `R` be finite and `p` a condition on sites, such that no nonempty part of `R` satisfies `p` with
all its outside neighbours failing it. If a step from `R` to a site outside `R` with `p` leads to `|t| ≥ L`, steps from `R`
change `t` by at most 3, and `p` holds at a site of `R` with `|t| ≤ 3`, then the sites of `R` with `p` have first coordinates
within 10 of every point of `[L/4, 3L/4]` or of every point of `[-3L/4, -L/4]`. -/
def SideExit : Prop :=
  ∀ (R : Finset Z2) (p : Z2 → Prop) (t : Z2 → ℝ) (L : ℝ) (x : Z2), 0 < L → x ∈ R → p x → |t x| ≤ 3 →
    (∀ z ∈ R, ∀ d, |t (z + step d) - t z| ≤ 3) →
    (∀ z ∈ R, ∀ d, z + step d ∉ R → p z → p (z + step d) → L ≤ |t (z + step d)|) →
    (∀ S : Finset Z2, S.Nonempty → S ⊆ R → (∀ z ∈ S, p z) → ∃ z ∈ S, ∃ d, z + step d ∉ S ∧ p (z + step d)) →
      ∃ ω : ℝ, (ω = 1 ∨ ω = -1) ∧ ∀ u ∈ Icc (L / 4) (3 * L / 4), ∃ z ∈ R, p z ∧ |ω * u - t z| ≤ 10

end AlignedRotor
