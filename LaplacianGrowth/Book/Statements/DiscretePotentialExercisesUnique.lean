import LaplacianGrowth.Graph.Laplacian
import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Walk.Basic
import LaplacianGrowth.Potential.GreenZd
import LaplacianGrowth.Growth.ExternalDLA.HighDimDefs

/-!
# Statements of exercises: `chapter-discrete-potential-theory.tex` (uniqueness of the Green function, harmonic measure in the transient case)

One `Prop` per exercise `\label`. Book pin `65beea4` (docstring line numbers refer to `65beea4`). The objects are those of
`LaplacianGrowth/Book/Statements/DiscretePotential.lean` and `LaplacianGrowth/Book/Statements/ExternalDLAHighDim.lean`:
`Δ^∙` is `(zd d).laplacian` (the sum `∑_{y∼x}(f(y) - f(x))`), `𝒢` is `zdGreen d` (for `d = 2` it is `-a`), `a` is
`potentialKernel 2`, `|x|` is `zdNorm x`, simple random walk from `x` is `(zd d).walkPath x ω` under `driverLaw`, `τ_K`
is `Digraph.hitTime K` and `τ_K^+` is `Digraph.returnTime K`; `P_y{X_{τ_K} = x}` (the event includes `τ_K < ∞`) is
`zdHitProb d K y x`, `P_y{τ_K < ∞}` is `zdHitFiniteProb d K y`, `esc_K` is `zdEsc d K` and `cap(K)` is `zdCap d K`;
`E_y[F(X_{τ_K})]` for `d = 2` (where `τ_K < ∞` almost surely) is `zdHitExp 2 K F y`, and the harmonic measure from
infinity `ℋ_K` of `ℤ²` is `extHarmonicMeasure K`. `|x| → ∞` is the cofinite filter of `ℤ^d`. Finite sets are
`Finset`s, coerced to sets.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph MeasureTheory Filter Topology

/-- `x.greenunique` (65beea4 line 3243): let `d ≥ 2`.
(a) `𝒢` is the unique function `u : ℤ^d → ℝ` of sublinear growth (`u(x)/|x| → 0` as `|x| → ∞`) with `Δ^∙ u = -δ_0`,
together with the normalization `u(x) → 0` as `|x| → ∞` when `d ≥ 3` and `u(0) = 0` when `d = 2`.
(b) Let `K ⊂ ℤ^d` be finite and nonempty, and let `u : ℤ^d → ℝ` satisfy `u(x)/|x| → 0` as `|x| → ∞` and `Δ^∙ u = 0`
off `K`. Then `u(x) = b - ∑_{y ∈ K} 𝒢(x - y) Δ^∙ u(y)` for a constant `b`, so that `u(x) → b` if `d ≥ 3`, and
`u(x) - s a(x) → b` if `d = 2`, where `s = ∑_{y ∈ K} Δ^∙ u(y)`.
(c) In part (b), `u(x) = E_x[u(X_{τ_K}) 1{τ_K < ∞}] + b P_x{τ_K = ∞}` if `d ≥ 3`, and `u(x) = s U_K(x) + E_x[u(X_{τ_K})]`
if `d = 2`, with the function `U_K` of `l.external-harmonic-measure-exists`(b).
Reading choices: (a) is the equivalence, for every `u`, of the listed properties with `u = 𝒢` (existence and
uniqueness); the normalization is written as the two implications `d ≥ 3 → u → 0` and `d = 2 → u(0) = 0`. `δ_0(x)` is
`if x = 0 then 1 else 0`. "Sublinear growth" is `Tendsto (fun x => u x / |x|) cofinite (𝓝 0)` (the value at `x = 0`,
where `|x| = 0`, does not enter the cofinite limit). Parts (b) and (c) are stated separately for `d ≥ 3` and for
`d = 2` (in the plane the objects `a`, `U_K`, `ℋ_K` live on `ℤ²`); in each, (c) is about the same constant `b` as (b)
("in part (b)"), so the two parts share one existential `b`. In (c) for `d ≥ 3`, `E_x[u(X_{τ_K}) 1{τ_K < ∞}]` is the
integral of `u(X_{τ_K})` on `{τ_K ≠ ∞}` and `0` elsewhere, and `P_x{τ_K = ∞}` is the probability of
`{τ_K = ⊤}`. In (c) for `d = 2`, `U_K` is, as in `l_external_harmonic_measure_exists`, the potential of `ℋ_K` minus
its value on `K`, read at any `z₀ ∈ K`: `U_K(x) = ∑_{v ∈ K} ℋ_K(v) a(x - v) - ∑_{v ∈ K} ℋ_K(v) a(z₀ - v)`; the remark
that `U_K` vanishes on `K` and differs from `a` by a bounded function recalls that lemma and is not part of what is to
be shown. -/
def x_greenunique : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∀ u : (Fin d → ℤ) → ℝ,
    (Tendsto (fun x => u x / zdNorm x) cofinite (𝓝 0) ∧
        (∀ x, (zd d).laplacian u x = -(if x = 0 then 1 else 0)) ∧
        (3 ≤ d → Tendsto u cofinite (𝓝 0)) ∧ (d = 2 → u 0 = 0)) ↔ u = zdGreen d) ∧
  (∀ d : ℕ, 3 ≤ d → ∀ K : Finset (Fin d → ℤ), K.Nonempty → ∀ u : (Fin d → ℤ) → ℝ,
    Tendsto (fun x => u x / zdNorm x) cofinite (𝓝 0) → (∀ x ∉ K, (zd d).laplacian u x = 0) →
      ∃ b : ℝ, (∀ x, u x = b - ∑ y ∈ K, zdGreen d (x - y) * (zd d).laplacian u y) ∧
        Tendsto u cofinite (𝓝 b) ∧
        ∀ x, u x = (∫ ω, (if Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) ≠ ⊤ then
              u ((zd d).walkPath x ω (Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat)
            else 0) ∂driverLaw) +
          b * (driverLaw {ω | Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) = ⊤}).toReal) ∧
  (∀ K : Finset (Fin 2 → ℤ), K.Nonempty → ∀ u : (Fin 2 → ℤ) → ℝ,
    Tendsto (fun x => u x / zdNorm x) cofinite (𝓝 0) → (∀ x ∉ K, (zd 2).laplacian u x = 0) →
      ∃ b : ℝ, (∀ x, u x = b - ∑ y ∈ K, zdGreen 2 (x - y) * (zd 2).laplacian u y) ∧
        Tendsto (fun x => u x - (∑ y ∈ K, (zd 2).laplacian u y) * potentialKernel 2 x) cofinite (𝓝 b) ∧
        ∀ z₀ ∈ K, ∀ U : (Fin 2 → ℤ) → ℝ,
          (∀ x, U x = ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) -
            ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (z₀ - v)) →
          ∀ x, u x = (∑ y ∈ K, (zd 2).laplacian u y) * U x + zdHitExp 2 (K : Set (Fin 2 → ℤ)) u x)

/-- `x.transient-harmonic-measure` (65beea4 line 3326): let `d ≥ 3`, let `X` be simple random walk on `ℤ^d` with the
hitting times `τ_E`, let `K ⊂ ℤ^d` be finite and nonempty, and let `τ_K^+ = inf{n ≥ 1 : X_n ∈ K}`.
(a) `lim_{|y|→∞} P_y{X_{τ_K} = x} = 0` for every `x ∈ K`.
(b) For every `x ∈ K`, `lim_{|y|→∞} P_y{X_{τ_K} = x | τ_K < ∞} = esc_K(x)/cap(K)`, where `esc_K(x) = P_x{τ_K^+ = ∞}`
and `cap(K) = ∑_{x ∈ K} esc_K(x)`.
Reading choices: `P_y{X_{τ_K} = x}` is the probability of `{τ_K < ∞, X_{τ_K} = x}` (`zdHitProb`); the conditional
probability is `P_y{τ_K < ∞, X_{τ_K} = x} / P_y{τ_K < ∞}`, as in `p_hd_harmonic` (Lean's `/ 0 = 0` is not reached: from
every `y` the walk hits `K` with positive probability). `|y| → ∞` is the cofinite filter of `ℤ^d`. -/
def x_transient_harmonic_measure : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ K : Finset (Fin d → ℤ), K.Nonempty →
    (∀ x ∈ K, Tendsto (fun y => zdHitProb d K y x) cofinite (𝓝 0)) ∧
    ∀ x ∈ K, Tendsto (fun y => zdHitProb d K y x / zdHitFiniteProb d K y) cofinite
      (𝓝 (zdEsc d K x / zdCap d K))

end LaplacianGrowth.Book.Statement
