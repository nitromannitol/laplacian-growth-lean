import LaplacianGrowth.Growth.ExternalDLA.HighDimDefs

/-!
# Statements: `chapter-external-dla.tex`, dimension `d ≥ 3` (frozen)

One `Prop` per labelled result of the starred section `s.external-dla-highdim` (lines 669-1224), in book order (book pin
`65beea4`): `p.hd-harmonic`, `p.hd-capacity-diameter`, `l.hd-ancestral`, `p.hd-skeleton-potential`, `l.hd-skeleton`,
`t.hd-kesten`, `l.hd-budget`, `t.hd-lawler`. Docstring line numbers are lines of `chapter-external-dla.tex` of
`65beea4`: the `\label` line, then the lines of the statement. Definitions in
`LaplacianGrowth/Growth/ExternalDLA/HighDimDefs.lean` (`d ≥ 3` objects) and
`LaplacianGrowth/Growth/ExternalDLA/Defs.lean` (growth processes, external DLA, `rad`, `diam`, connected sets). The
equations derived in the text
(`eq:hd-green-bounds`, `eq:hd-skeleton-sum`, `eq:hd-dla-law`, `eq:hd-one-step`, `eq:hd-telescoping`) are not labels
here.

Readings common to all statements:

* `ℤ^d` is `Fin d → ℤ` with `zd d` its lattice digraph, `|x|` is `zdNorm x`, `|x|_∞` is `Digraph.supNormZ x`,
  `rad` and `diam` are `zdRad` and `zdDiam`, and `𝒢` is `zdGreen d` (for `d ≥ 3` a limit that exists, `zdGreen_eq`).
  Simple random walk from `y` is `(zd d).walkPath y` under `driverLaw`; `τ_K` is `Digraph.hitTime K` and `τ_K^+` is
  `Digraph.returnTime K` (lines 673-674).
* `P_y{τ_K < ∞}` is `zdHitFiniteProb d K y`, `P_y{X_{τ_K} = x, τ_K < ∞}` is `zdHitProb d K y x`, `esc_K` is `zdEsc d K`,
  `cap(K)` is `zdCap d K`, and `ℋ_K` is `zdHarmonicMeasureInf d K` (a `limUnder`, junk where the limit fails to exist;
  for finite nonempty `K` the limit exists by `p.hd-harmonic`(b)). Finite sets are `Finset`s, coerced to sets.
* External DLA on `ℤ^d` (line 787) is a process with `IsExternalDLA (zdHarmonicMeasureInf d)`, on an arbitrary
  probability space `(Ω, μ)`, `Ω : Type u`; the statements quantify over every such process (as in
  `d_external_dla`). `T_r` is `maxNormTime (fun n => X n ω) r` (in `ℕ∞`, finite for a growth process), `𝓕_{T_r}` is Mathlib's
  stopped σ-algebra of the filtration `(𝓕_n)` at the stopping time `T_r`, and `Ψ_m` is `skeletonPotential`.
* "The constants `c` and `C` depend only on `d`" (lines 674-676): every constant is quantified after `d` (and after
  `c_0` where the statement says so) and before everything else, in particular before the process.
* "Almost surely, ... for all sufficiently large `n`" is `∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ...`.
-/

open MeasureTheory Filter Topology
open scoped ProbabilityTheory

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth

/-- `p.hd-harmonic` (line 726, lines 726-742): let `d ≥ 3` and let `K ⊂ ℤ^d` be finite and nonempty. (a) For every
`y ∈ ℤ^d`, `P_y{τ_K < ∞} = 2d ∑_{x ∈ K} 𝒢(x - y) esc_K(x)` (`eq:hd-last-exit`); in particular
`cap(K) ≥ 1/(2d 𝒢(0))`. (b) For every `x ∈ K`, `lim_{|y|→∞} P_y{X_{τ_K} = x | τ_K < ∞} = esc_K(x)/cap(K)`. The
conditional probability is `P_y{X_{τ_K} = x, τ_K < ∞} / P_y{τ_K < ∞}` (Lean's `/ 0 = 0` is not reached: the walk hits
`K` with positive probability from every `y`), and `|y| → ∞` is the cofinite filter of `ℤ^d`. -/
def p_hd_harmonic : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ K : Finset (Fin d → ℤ), K.Nonempty →
    ((∀ y : Fin d → ℤ, zdHitFiniteProb d K y = 2 * d * ∑ x ∈ K, zdGreen d (x - y) * zdEsc d K x) ∧
        1 / (2 * d * zdGreen d 0) ≤ zdCap d K) ∧
      ∀ x ∈ K, Tendsto (fun y => zdHitProb d K y x / zdHitFiniteProb d K y) cofinite
        (𝓝 (zdEsc d K x / zdCap d K))

/-- `p.hd-capacity-diameter` (line 817, lines 817-827): let `d ≥ 3` and let `K ⊂ ℤ^d` be a finite connected set with
at least two sites. Then `cap(K) ≥ c diam(K)/log(diam(K) + 2)` if `d = 3` and `cap(K) ≥ c diam(K)` if `d ≥ 4`. The
constant `c` depends only on `d` (lines 674-676) and is positive (a lower bound with `c ≤ 0` says nothing, since
`cap ≥ 0`). Connected is `IsZdConnected` (the subgraph of `ℤ^d` induced on `K` is connected). -/
def p_hd_capacity_diameter : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ K : Finset (Fin d → ℤ), IsZdConnected (K : Set (Fin d → ℤ)) → 2 ≤ K.card →
    (d = 3 → c * zdDiam K / Real.log (zdDiam K + 2) ≤ zdCap d K) ∧ (4 ≤ d → c * zdDiam K ≤ zdCap d K)

/-- `l.hd-ancestral` (line 888, lines 888-896): let `(𝒳_n)` be external DLA on `ℤ^d` with `d ≥ 3`, and let `r ≥ 1` be
an integer. Then there is a nearest-neighbour path `(v_0, v_1, …, v_r)` with `|v_0|_∞ = r` and `|v_i|_∞ > r` for
`1 ≤ i ≤ r`, whose sites `v_1, …, v_r` are added at times `t_1 < t_2 < ⋯ < t_r` with `T_r < t_1` and `t_r ≤ T_{2r}`. At
most `C r^{d-1} (2d)^r` nearest-neighbour paths `(v_0, …, v_r)` have `|v_0|_∞ = r`.

A path is `v : Fin (r + 1) → ℤ^d` with `v_i ∼ v_{i+1}` in `zd d`; `v_i` for `1 ≤ i ≤ r` is `v i.succ` with
`i : Fin r`, added at the time `t i` (`Z (t i) = v i.succ`, "added at time `t`" means equal to `Z_t`, line 878). For
strictly increasing times, `T_r < t_1` and `t_r ≤ T_{2r}` is the same as `T_r < t_i ≤ T_{2r}` for every `i`, which is
how it is written. The path exists for every outcome (the book's proof is pathwise). The count is: the set of such
paths is finite and has at most `C r^{d-1} (2d)^r` elements, `C` depending only on `d`. -/
def l_hd_ancestral : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ)) (Z : ℕ → Ω → Fin d → ℤ),
      IsExternalDLA (zdHarmonicMeasureInf d) μ X Z → ∀ r : ℕ, 1 ≤ r → ∀ ω : Ω,
        ∃ v : Fin (r + 1) → Fin d → ℤ, (∀ i : Fin r, (zd d).Adj (v i.castSucc) (v i.succ)) ∧
          Digraph.supNormZ (v 0) = r ∧ (∀ i : Fin r, r < Digraph.supNormZ (v i.succ)) ∧
          ∃ t : Fin r → ℕ, StrictMono t ∧
            (∀ i, maxNormTime (fun n => X n ω) r < t i ∧ (t i : ℕ∞) ≤ maxNormTime (fun n => X n ω) (2 * r)) ∧
            ∀ i, Z (t i) ω = v i.succ) ∧
    ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
      {v : Fin (r + 1) → Fin d → ℤ |
          (∀ i : Fin r, (zd d).Adj (v i.castSucc) (v i.succ)) ∧ Digraph.supNormZ (v 0) = r}.Finite ∧
        ({v : Fin (r + 1) → Fin d → ℤ |
            (∀ i : Fin r, (zd d).Adj (v i.castSucc) (v i.succ)) ∧ Digraph.supNormZ (v 0) = r}.ncard : ℝ) ≤
          C * (r : ℝ) ^ (d - 1) * (2 * d : ℝ) ^ r

/-- `p.hd-skeleton-potential` (line 946, lines 946-957): let `(𝒳_n)` be external DLA on `ℤ^d` with `d ≥ 4`. Then
there are constants `c_0 > 0` and `C` such that, for every integer `r ≥ 1`,
`P{Ψ_{T_{2r}} < c_0 r (r + 1) | 𝓕_{T_r}} ≤ C r^{d-1} e^{-r}`. Consequently, almost surely `Ψ_{T_{2r}} ≥ c_0 r (r + 1)`
for all sufficiently large `r`.

`Ψ` is `skeletonPotential`, built on the sites `x_0, …, x_r` of `𝒳_{T_r}` chosen by the fixed rule `zdSkeleton`
(lines 921-927; the coordinate `k` and the sign are those the rule finds, the book's `k = 1` and positive sign being a
simplification of notation, lines 926-927); `Ψ_{T_{2r}}` reads `T_{2r}` as `(maxNormTime _ (2 * r)).toNat`, finite for a
growth process. The conditional probability is Mathlib's `μ⟦E | 𝓕_{T_r}⟧`, a conditional expectation, so the bound
holds almost surely; the event is measurable (`IsGrowthProcess.measurableSet_skeletonPotential_lt`), so this is not a
junk value. -/
def p_hd_skeleton_potential : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∃ c₀ C : ℝ, 0 < c₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ)) (Z : ℕ → Ω → Fin d → ℤ)
      (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z),
      (∀ r : ℕ, 1 ≤ r → ∀ᵐ ω ∂μ,
        (μ⟦{ω' | skeletonPotential (fun n => X n ω') r (maxNormTime (fun n => X n ω') (2 * r)).toNat <
              c₀ * r * (r + 1)} | (h.isStoppingTime_maxNormTime r).measurableSpace⟧) ω ≤
          C * (r : ℝ) ^ (d - 1) * Real.exp (-(r : ℝ))) ∧
      ∀ᵐ ω ∂μ, ∀ᶠ r : ℕ in atTop,
        c₀ * r * (r + 1) ≤ skeletonPotential (fun n => X n ω) r (maxNormTime (fun n => X n ω) (2 * r)).toNat

/-- `l.hd-skeleton` (line 1025, lines 1025-1035): let `d ≥ 4` and `c_0 > 0`. There are constants `c > 0` and `r_0`,
depending only on `d` and `c_0`, such that the following holds. Let `r ≥ r_0` be an integer, let `x_0, …, x_r ∈ ℤ^d`
have first coordinates `(x_i)_1 = i`, and let `F ⊂ ℤ^d` be a finite set with
`2d ∑_{i=0}^r ∑_{y ∈ F} 𝒢(x_i - y) ≥ c_0 r (r + 1)`. Then `|F| ≥ c r^{(d+1)/2}`.

The sites are `x : ℕ → ℤ^d` (only `x 0, …, x r` matter), the first coordinate is the coordinate `⟨0, _⟩ : Fin d`, and
`r_0` is a natural number (an integer `r ≥ r_0` for a real `r_0` is the same as `r ≥ ⌈r_0⌉`). -/
def l_hd_skeleton : Prop :=
  ∀ d : ℕ, ∀ hd : 4 ≤ d, ∀ c₀ : ℝ, 0 < c₀ → ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    ∀ x : ℕ → Fin d → ℤ, (∀ i ≤ r, x i ⟨0, by omega⟩ = i) → ∀ F : Finset (Fin d → ℤ),
      c₀ * r * (r + 1) ≤ 2 * d * ∑ i ∈ Finset.range (r + 1), ∑ y ∈ F, zdGreen d (x i - y) →
        c * (r : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ F.card

/-- `t.hd-kesten` (line 1080, lines 1080-1084): let `(𝒳_n)` be external DLA on `ℤ^d` with `d ≥ 4`. Then there is a
constant `C` such that, almost surely, `rad(𝒳_n) ≤ C n^{2/(d+1)}` for all sufficiently large `n`. `C` depends only on
`d` (lines 674-676), so it is quantified before the process. -/
def t_hd_kesten : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∃ C : ℝ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ)) (Z : ℕ → Ω → Fin d → ℤ),
      IsExternalDLA (zdHarmonicMeasureInf d) μ X Z →
        ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, zdRad (X n ω) ≤ C * (n : ℝ) ^ (2 / ((d : ℝ) + 1))

/-- `l.hd-budget` (line 1109, lines 1109-1123): let `d ≥ 3`, and let `A ⊂ E` be finite nonempty subsets of `ℤ^d`. Then
`cap(E) - cap(A) = ∑_{z ∈ E ∖ A} esc_E(z) P_z{τ_A = ∞} ≥ 0`. If, moreover, `E = A ∪ {z}` for a site `z ∉ A`, then
`1/cap(A) - 1/cap(E) ≥ ℋ_E(z)^2`. (`E` is nonempty because `A` is.) -/
def l_hd_budget : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ A E : Finset (Fin d → ℤ), A.Nonempty → A ⊆ E →
    (zdCap d E - zdCap d A = ∑ z ∈ E \ A, zdEsc d E z *
        (driverLaw {ω | Digraph.hitTime (A : Set (Fin d → ℤ)) ((zd d).walkPath z ω) = ⊤}).toReal ∧
      0 ≤ zdCap d E - zdCap d A) ∧
    ∀ z : Fin d → ℤ, z ∉ A → E = insert z A →
      zdHarmonicMeasureInf d E z ^ 2 ≤ 1 / zdCap d A - 1 / zdCap d E

/-- `t.hd-lawler` (line 1168, lines 1168-1173): let `(𝒳_n)` be external DLA on `ℤ^3`. Then there is a constant `C`
such that, almost surely, `rad(𝒳_n) ≤ C n^{1/2} (log n)^{1/4}` for all sufficiently large `n`. `C` is quantified before
the process (lines 674-676); `log` is the natural logarithm, positive for `n ≥ 2`. -/
def t_hd_lawler : Prop :=
  ∃ C : ℝ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin 3 → ℤ)) (Z : ℕ → Ω → Fin 3 → ℤ),
      IsExternalDLA (zdHarmonicMeasureInf 3) μ X Z →
        ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, zdRad (X n ω) ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) * (Real.log n) ^ (1 / 4 : ℝ)

end LaplacianGrowth.Book.Statement
