import LaplacianGrowth.Continuum.Basic

/-!
# Identification statements for definitions of the book (potential theory; book pin `65beea4`)

For four definitions that the library keeps, one `Prop` stating that the library declaration of
the row is the book's definition, written out in the book's words: the defining property of the book is spelled out
with Mathlib notions only (`IntegrableOn`, `∫`, `volume`, `Metric.ball`, ...), and the library declaration appears
once, on one side of an `↔` or of an equality. Proofs in `LaplacianGrowth/Book/Definitions/DefinitionsPotential.lean`.

* `d.harmonic` (`chapter-continuous-potential-theory.tex` line 37): `LaplacianGrowth.Continuum.IsMVHarmonicOn`.
* `d.superharmonic` (same file, line 155): `LaplacianGrowth.Continuum.IsSuperharmonicOn`.
* the unlabelled definition "Spherical Averaging Operator" (same file, line 318): `LaplacianGrowth.Continuum.sphereAvg`.
* `d.external-harmonic-measure` (`chapter-discrete-potential-theory.tex` line 2403): `LaplacianGrowth.extHarmonicMeasure`.

Common readings: `ℝ^d` is `EucSpace d` (`d ≥ 1`), `𝔹(x, r)` is `Metric.ball x r`, `∂𝔹(x, r)` is `Metric.sphere x r`,
`ω_d` is `unitBallVolume d`, the volume of the unit ball of `ℝ^d`, and `Avg_r u(y)` is written out by its formula of
`d.ballaverage` (line 22): `(ω_d r^d)⁻¹ ∫_{𝔹(y, r)} u`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `d.harmonic` (`chapter-continuous-potential-theory.tex` lines 37-43 at `65beea4`). Printed definition:
"Let `Ω` be an open set in `ℝ^d`. A function `u` defined on `Ω` is harmonic at a point `x ∈ Ω` if there exists a
neighborhood `x ∈ U ⊂ Ω` such that `u ∈ L¹(U)` and `u(y) = Avg_r u(y)` for all `𝔹(y, r) ⊂ U`. We say that `u` is
harmonic on `Ω` if it is harmonic at `x` for all `x ∈ Ω`."

The statement: `IsMVHarmonicOn Ω u` holds if and only if for every `x ∈ Ω` there is a neighbourhood `U` of `x` with
`U ⊂ Ω`, `u` integrable on `U`, and `u(y) = (ω_d r^d)⁻¹ ∫_{𝔹(y, r)} u` (`Avg_r u(y)`, `d.ballaverage`, line 22) for
every `y` and every `r > 0` with `𝔹(y, r) ⊂ U`.

Differences of form: `u` is a function on all of `ℝ^d` (only its values on `Ω` enter); a neighbourhood is a set
containing an open set around `x` (`U ∈ 𝓝 x`), which changes nothing as both conditions pass to the open interior; a
ball `𝔹(y, r)` has radius `r > 0`. -/
def d_harmonic : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → ℝ,
    IsMVHarmonicOn Ω u ↔
      ∀ x ∈ Ω, ∃ U : Set (EucSpace d), U ∈ 𝓝 x ∧ U ⊆ Ω ∧ IntegrableOn u U ∧
        ∀ y : EucSpace d, ∀ r : ℝ, 0 < r → Metric.ball y r ⊆ U →
          u y = (unitBallVolume d * r ^ d)⁻¹ * ∫ z in Metric.ball y r, u z

/-- `d.superharmonic` (`chapter-continuous-potential-theory.tex` lines 155-163 at `65beea4`). Printed definition:
"Let `Ω ⊂ ℝ^d` be an open set, and `u` a function on `Ω` taking values in `ℝ ∪ {+∞}`. We say that `u` is superharmonic
at `x ∈ Ω` if there is a neighborhood `W` of `x` such that `u ∈ L¹(W)` and `u(y) ≥ Avg_r u(y)` for all `𝔹(y, r) ⊂ W`.
We say that `u` is superharmonic on `Ω` if it is superharmonic at `x` for all `x ∈ Ω`." (The sentences on subharmonic
functions that follow, line 162, are not part of this row.)

The statement: for `u` with values in `[-∞, +∞]` that are not `-∞` on `Ω` (values in `ℝ ∪ {+∞}`),
`IsSuperharmonicOn Ω u` holds if and only if for every `x ∈ Ω` there is a neighbourhood `W` of `x` with `W ⊂ Ω`,
`u ∈ L¹(W)` (`u` is almost everywhere measurable on `W` and `∫_W |u| < ∞`, with `|±∞| = +∞`), and
`u(y) ≥ (ω_d r^d)⁻¹ ∫_{𝔹(y, r)} u` for every `y` and every `r > 0` with `𝔹(y, r) ⊂ W`.

Differences of form: as in `d_harmonic` (`u` defined on `ℝ^d`, `W ∈ 𝓝 x`, `r > 0`); the book does not write
`W ⊂ Ω`, but `u` is "a function on `Ω`", so `u ∈ L¹(W)` and the values `u(y)` for `y ∈ W` are defined only when
`W ⊂ Ω`: the condition is implied by the printed sentence, and is written out as in `d.harmonic`; the hypothesis that
`u` is not `-∞` on `Ω` restricts the equivalence to the book's functions, those with values in `ℝ ∪ {+∞}`; Mathlib has no integral of functions with
values in `[-∞, +∞]`, so `∫_{𝔹(y, r)} u` is the integral of the real values `(u z).toReal`, which is the book's
integral since `u ∈ L¹(W)` makes `u` finite almost everywhere on the ball. -/
def d_superharmonic : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → EReal, (∀ x ∈ Ω, u x ≠ ⊥) →
    (IsSuperharmonicOn Ω u ↔
      ∀ x ∈ Ω, ∃ W : Set (EucSpace d), W ∈ 𝓝 x ∧ W ⊆ Ω ∧
        (AEMeasurable u (volume.restrict W) ∧ ∫⁻ y in W, (u y).abs < ∞) ∧
        ∀ y : EucSpace d, ∀ r : ℝ, 0 < r → Metric.ball y r ⊆ W →
          (((unitBallVolume d * r ^ d)⁻¹ * ∫ z in Metric.ball y r, (u z).toReal : ℝ) : EReal) ≤ u y)

/-- `anchor:Spherical Averaging Operator`, the unlabelled definition of `chapter-continuous-potential-theory.tex`
lines 318-325 at `65beea4`, with the surface measure of lines 306-315. Printed definition: "Let `u` be a Borel function
defined on an open set `Ω ⊂ ℝ^d`. Let `avg_r u(x) ≔ ⨍_{∂𝔹(x, r)} u(y) dS(y) ≔ (d ω_d r^{d-1})⁻¹ ∫_{∂𝔹(x, r)} u(y) dS(y)`,
whenever these integrals are defined." The surface measure (lines 306-312): "The surface measure `S(A)` of a Borel set
`A ⊂ ∂𝔹(0, r) ⊂ ℝ^d` can be defined using the cone `Cone(A) ≔ {Rx : R ≥ 0 and x ∈ A}`. Namely, let `S(A) ≔ f_A'(r)`,
where `f_A(t) ≔ Leb(Cone(A) ∩ 𝔹(0, t))`", and (lines 314-315) "by scaling, `f_A(t) = t^d f_A(1)`, so
`S(A) = d r^{d-1} f_A(1)`."

The statement, for `d ≥ 1`, `x ∈ ℝ^d` and `r > 0`: (1) there is a measure `S` on `ℝ^d` with
`S(A) = d r^{d-1} Leb(Cone(A ∩ ∂𝔹(x, r) - x) ∩ 𝔹(0, 1))` for every Borel set `A` (the surface measure of `∂𝔹(x, r)`:
the book's `S` of the sphere translated to the origin, put on `∂𝔹(x, r)`); (2) for every such `S` and every `u`,
`sphereAvg u x r = (d ω_d r^{d-1})⁻¹ ∫ u dS`. The formula determines `S` on all Borel sets, so `S` is unique.

Differences of form: `S` is given by its derived form `S(A) = d r^{d-1} f_A(1)`, printed at line 315 (derived
there from the defining `S(A) = f_A'(r)` of line 309 by the scaling `f_A(t) = t^d f_A(1)`), not by the derivative;
the sphere `∂𝔹(x, r)` is moved to `∂𝔹(0, r)` by `y ↦ y - x` (the book writes `S` on spheres centred at the origin and
uses it on `∂𝔹(x, r)` without comment); `u` is real valued on `ℝ^d`, and the equality is stated for every `u`: when
`u` is not integrable both sides are `0` (Mathlib's integral and average of a non-integrable function), the case the
book leaves undefined. -/
def d_spherical_averaging_operator : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (x : EucSpace d) (r : ℝ), 0 < r →
    (∃ S : Measure (EucSpace d), ∀ A : Set (EucSpace d), MeasurableSet A →
        S A = ENNReal.ofReal (d * r ^ (d - 1)) *
          volume ({z | ∃ t : ℝ, 0 ≤ t ∧ ∃ a ∈ A ∩ Metric.sphere x r, z = t • (a - x)} ∩ Metric.ball 0 1)) ∧
    ∀ S : Measure (EucSpace d), (∀ A : Set (EucSpace d), MeasurableSet A →
        S A = ENNReal.ofReal (d * r ^ (d - 1)) *
          volume ({z | ∃ t : ℝ, 0 ≤ t ∧ ∃ a ∈ A ∩ Metric.sphere x r, z = t • (a - x)} ∩ Metric.ball 0 1)) →
      ∀ u : EucSpace d → ℝ, sphereAvg u x r = (d * unitBallVolume d * r ^ (d - 1))⁻¹ * ∫ y, u y ∂S

/-- `d.external-harmonic-measure` (`chapter-discrete-potential-theory.tex` lines 2403-2416 at `65beea4`). Printed
definition: "Let `K ⊂ ℤ²` be finite and nonempty. The harmonic measure of `K` from infinity is
`ℋ_K(x) ≔ lim_{|y|→∞} P_y{X_{τ_K} = x}` for every `x ∈ K`. For a finite nonempty set `A ⊂ ℤ²`, we write
`H_A(z) ≔ ℋ_{∂A}(z)` for every `z ∈ ∂A`, for the harmonic measure of its outer boundary." Here (lines 2399-2401)
`X` is simple random walk on `ℤ²` and `τ_K` the hitting time of `K`.

The statement: for `K ⊂ ℤ²` finite and nonempty and `x ∈ K`, `P_y{X_{τ_K} = x}` tends to `extHarmonicMeasure K x` as
`|y| → ∞`: for every `ε > 0` there is `R` with `|P_y{X_{τ_K} = x} - extHarmonicMeasure K x| < ε` whenever `|y| ≥ R`.
`P_y{X_{τ_K} = x}` is written out: the walk from `y` is `(zd 2).walkPath y ω` driven by `ω` of law `driverLaw`,
`τ_K` is `Digraph.hitTime K` of the path, and the event is `{τ_K < ∞, X_{τ_K} = x}`; `|y|` is `zdNorm y`.

Differences of form: the book's definition presupposes that the limit exists; the statement includes the existence of
the limit, which is part (a) of `l.external-harmonic-measure-exists` (proved in the library,
`LaplacianGrowth.ExternalHarmonicMeasure.external_harmonic_measure_exists`) (a limit is unique, so the statement says that `extHarmonicMeasure K x` is the book's `ℋ_K(x)`); the event `X_{τ_K} = x` is read
on `{τ_K < ∞}`, the walk in `ℤ²` hitting `K` almost surely (`l.polya`); the notation `H_A` of the same definition is
not a separate declaration (it is `extHarmonicMeasure` of the outer boundary `(zd 2).outerBoundary A`). -/
def d_external_harmonic_measure : Prop :=
  ∀ K : Finset (Fin 2 → ℤ), K.Nonempty → ∀ x ∈ K, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : Fin 2 → ℤ, R ≤ zdNorm y →
    |(driverLaw {ω | Digraph.hitTime (K : Set (Fin 2 → ℤ)) ((zd 2).walkPath y ω) ≠ ⊤ ∧
        (zd 2).walkPath y ω (Digraph.hitTime (K : Set (Fin 2 → ℤ)) ((zd 2).walkPath y ω)).toNat = x}).toReal -
      extHarmonicMeasure (K : Set (Fin 2 → ℤ)) x| < ε

end LaplacianGrowth.Book.Statement
