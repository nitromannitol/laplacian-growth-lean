import LaplacianGrowth.Growth.DivisibleScaling.Defs
import LaplacianGrowth.Divisible.Basic
import LaplacianGrowth.Sandpile.GrowthInfinite

/-!
# Statements: `chapter-divisible-zd-scaling.tex` (frozen)

One `Prop` per labelled result of the chapter, in book order (book pin `65beea4`): `t.divsandcirc`, `l.pointsourceobstacle`,
`p.divsandodomquadraticgrowth`, `l.finite-source-topplings`, `p.abelian-ball-bounds`. Docstring line numbers are lines of
`chapter-divisible-zd-scaling.tex` of `65beea4` (for `l_finite_source_topplings`, of `2b6269b`): the `\label` line, then the lines of the statement. Definitions in
`LaplacianGrowth/Growth/DivisibleScaling/Defs.lean`. `l_finite_source_topplings_v2` is the successor of
`l_finite_source_topplings` at book pin `65beea4` (its docstring cites lines of `65beea4`).

Readings common to all statements:

* `ℤ^d` is `Fin d → ℤ` with the lattice digraph `zd d`; `Δ` is `(zd d).laplacian` (`∑_{y∼x} (f(y) - f(x))`, no `1/2d`);
  `|x|` is `zdNorm x`; `𝔹^∙_r = {x : |x| < r}` is `zdBall d r` (empty for `r ≤ 0`, lines 65-66); `ω_d` is `unitBallVolume d`;
  `𝒢` of `ℤ^d` is `zdGreen d` (lines 68-71); the Green function `𝒢` of `ℝ^d` is `contGreen d`; `κ` is `potentialKappa`;
  `𝐞₁` is `eucBasis d ⟨0, _⟩`; `r = (m/ω_d)^{1/d}` is `pointSourceRadius d m`.
* The divisible sandpile from `m δ₀` is `(zd d).divOdometerLim (Pi.single 0 m) v` (odometer `u_∞`, in `[0, ∞]`) and
  `(zd d).divFinal (Pi.single 0 m) v` (final configuration `σ_∞`) for a thorough toppling sequence `v`, quantified over every
  thorough `v` as in the frozen `t_LAP`. By `l.odom-support` (ii) and `t.LAP` (ii) (both proved) `m δ₀` stabilizes and `u_∞`
  is finite and does not depend on `v`; `t_divsandcirc` repeats the finiteness of `u_∞` and `σ_∞ ∈ [0, 1]` (the codomains
  printed at line 89), and real-valued estimates read `u_∞(x)` as `(u_∞ x).toReal`, never the junk value of `⊤`.
* The abelian sandpile from `n δ₀` is `zdSandpile (Pi.single 0 (n : ℤ))`, a finite sequence of topplings is a list `l` of
  sites, `IsLegal` says every toppling is legal (at least `2d` grains, line 420), `IsStable` that every site holds at most
  `2d - 1` grains (line 419), the odometer is `zdCnt l` (lines 412-413) and the sandpile at the end is `toppleList`.
* "A constant `c = c(d)`" is `∃ c` after `d` and before every other datum; `C(d, a)` and `C(b, d)` come after `a` and `b`.
-/

open scoped ENNReal

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-! ### Section `s.pointsource-ball`: spherical asymptotics for a point source -/

/-- `t.divsandcirc` (65beea4 line 86, statement lines 85-111): let `d ≥ 2`, `m > 0`, `r = (m/ω_d)^{1/d}`, `σ_∞ : ℤ^d → [0,1]`
and `u_∞ : ℤ^d → [0, ∞)` the final configuration and the odometer of the divisible sandpile from `m δ₀`, and
`D_m = {σ_∞ = 1}`. There is `c = c(d) > 0` such that (i) `𝔹^∙_{r-c} ⊂ {u_∞ > 0} ⊂ D_m ⊂ 𝔹^∙_{r+c}`, and (ii) for every
`x ∈ 𝔹^∙_{r+c}`, `u_∞(x) = m 𝒢(x) - m 𝒢(r 𝐞₁) + (|x|² - r²)/(2d) + m κ 1_{d=2} + O(1)` (`eq:pointsourceodomest`, lines
102-108), the `O(1)` constant depending only on `d`.

(reading: the first conjunct is the typing of line 89, `u_∞ < ∞` and `0 ≤ σ_∞ ≤ 1` everywhere; it makes `.toReal` in (ii)
the real odometer. `{u_∞ > 0}` is read in `[0, ∞]`. "`= … + O(1)` with a constant depending only on `d`" is
`∃ C` after `d` (and after `c`), with `|u_∞(x) - (…)| ≤ C` for every `m > 0`, thorough `v` and `x ∈ 𝔹^∙_{r+c}`. The value
`𝒢(x)` at `x = 0` is the real number `zdGreen d 0` (`-a(0) = 0` for `d = 2`), not a junk value, and `𝒢(r 𝐞₁)` is taken
at `r > 0`.) -/
def t_divsandcirc : Prop :=
  ∀ d : ℕ, ∀ hd : 2 ≤ d, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ m : ℝ, 0 < m → ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
    (∀ x, (zd d).divOdometerLim (Pi.single 0 m) v x < ⊤ ∧
      0 ≤ (zd d).divFinal (Pi.single 0 m) v x ∧ (zd d).divFinal (Pi.single 0 m) v x ≤ 1) ∧
    (zdBall d (pointSourceRadius d m - c) ⊆ {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ∧
      {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ⊆ {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ∧
      {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ⊆ zdBall d (pointSourceRadius d m + c)) ∧
    ∀ x ∈ zdBall d (pointSourceRadius d m + c),
      |((zd d).divOdometerLim (Pi.single 0 m) v x).toReal -
          (m * zdGreen d x - m * contGreen d (pointSourceRadius d m • eucBasis d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) +
            (zdNorm x ^ 2 - pointSourceRadius d m ^ 2) / (2 * d) + (if d = 2 then m * potentialKappa else 0))| ≤ C

/-- `l.pointsourceobstacle` (65beea4 line 193, statement lines 192-213): let `d ≥ 2`, `m > 0`, `r = (m/ω_d)^{1/d}`, and `γ`,
`γ_r` the obstacle and the constant of `eq:pointsourceobstacle` and `eq:pointsource-reference`. There is `C = C(d) < ∞`
with: (i) `γ_r - γ(x) ≥ (r - |x|)²/(2d) - C` for every `x` with `|x| > r/4`; (ii) for every `b > 0`, `|γ_r - γ(x)|` is
bounded by a constant depending only on `b` and `d` for `x ∈ 𝔹^∙_{r+b} ∖ 𝔹^∙_{r-b}`; (iii) `γ_r - γ(x) ≥ (r - |x|)²/(8d) - C`
for every `x ∈ ℤ^d`.

(reading: `C` is chosen after `d` only, so it is uniform in `m`; in (ii) the constant `C_b` is chosen after `b` and before
`m`. `γ(0) = -m 𝒢(0)` is a real number, so (iii) at `x = 0` reads no junk value.) -/
def l_pointsourceobstacle : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ,
    (∀ m : ℝ, 0 < m → ∀ x : Fin d → ℤ, pointSourceRadius d m / 4 < zdNorm x →
      (pointSourceRadius d m - zdNorm x) ^ 2 / (2 * d) - C ≤ pointSourceReference d m - pointSourceObstacle d m x) ∧
    (∀ b : ℝ, 0 < b → ∃ Cb : ℝ, ∀ m : ℝ, 0 < m →
      ∀ x ∈ zdBall d (pointSourceRadius d m + b) \ zdBall d (pointSourceRadius d m - b),
        |pointSourceReference d m - pointSourceObstacle d m x| ≤ Cb) ∧
    ∀ m : ℝ, 0 < m → ∀ x : Fin d → ℤ,
      (pointSourceRadius d m - zdNorm x) ^ 2 / (8 * d) - C ≤ pointSourceReference d m - pointSourceObstacle d m x

/-- `p.divsandodomquadraticgrowth` (65beea4 line 358, statement lines 357-369): let `d ≥ 2`, `m > 0`, `u_∞ : ℤ^d → ℝ_{≥0}`
the divisible sandpile odometer from `m δ₀`, and `r = (m/ω_d)^{1/d}`. There is `C = C(d) < ∞` with
`u_∞(x) ≥ (r - |x|)²/2 - C` for `x ∈ 𝔹^∙_r ∖ 𝔹^∙_{r/3}`.

(reading: `u_∞(x)` is `(u_∞ x).toReal`; `u_∞` is finite by `l.odom-support` (ii) and `t.LAP` (ii), and its finiteness is the
first conjunct of `t_divsandcirc`, so this is the real odometer. `C` is chosen after `d` only.) -/
def p_divsandodomquadraticgrowth : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∀ m : ℝ, 0 < m → ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
    ∀ x ∈ zdBall d (pointSourceRadius d m) \ zdBall d (pointSourceRadius d m / 3),
      (pointSourceRadius d m - zdNorm x) ^ 2 / 2 - C ≤ ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal

/-! ### Section `s.abelian-ball-bounds`: abelian sandpile from a point source -/

/-- `l.finite-source-topplings` (2b6269b line 426, statement lines 425-438): let `d ≥ 1` and `n ≥ 1` be integers and start
the abelian sandpile on `ℤ^d` with `n` grains at `0` and no grains elsewhere. (i) If `A` is a finite set of sites and a
finite sequence of legal topplings topples every site of `A` at least once, then at the end of the sequence the sites of
`A` hold in total at least as many grains as there are edges of `ℤ^d` with both endpoints in `A`. (ii) Every sequence of
legal topplings is finite. (iii) Two finite sequences of legal topplings that both end in stable sandpiles topple each site
the same number of times.

(reading: the edges of `ℤ^d` with both endpoints in `A` are the unordered pairs `s(x, y)` of sites of `A` (`A.sym2`) that
are edges of the simple graph `zdGraph d` of `ℤ^d`; the grains at `x` at the end are `toppleList σ l` at the site `x` (every
site is a non-sink for `d ≥ 1`). (ii) says that no infinite sequence of sites has all its finite initial segments legal,
the form of the frozen `Statement` for the sandpile chapter; it does not claim a uniform bound on the length, which the
proof gives (line 481 at the pin `2b6269b`). In (iii) the number of topplings at `x` is `zdCnt l x`.) -/
def l_finite_source_topplings : Prop :=
  ∀ d : ℕ, ∀ hd : 1 ≤ d, ∀ n : ℕ, 1 ≤ n →
    (∀ (A : Finset (Fin d → ℤ)) (l : List (zd d).NonSink),
      (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l → (∀ x ∈ A, 0 < zdCnt l x) →
        ((A.sym2.filter (· ∈ (zdGraph d).edgeSet)).card : ℤ) ≤
          ∑ x ∈ A, (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨x, zd_deg_ne_zero hd x⟩) ∧
    (¬ ∃ s : ℕ → (zd d).NonSink, ∀ t, (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) ((List.range t).map s)) ∧
    ∀ l l' : List (zd d).NonSink,
      (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l →
      (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l) →
      (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l' →
      (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l') →
        ∀ x : Fin d → ℤ, zdCnt l x = zdCnt l' x

/-- `l.finite-source-topplings` (65beea4 line 426, statement lines 425-438). Successor of `l_finite_source_topplings` at
book pin `65beea4`, where (ii) (line 435) states a bound on the length: let `d ≥ 1` and `n ≥ 1` be integers and start the
abelian sandpile on `ℤ^d` with `n` grains at `0` and no grains elsewhere. (i) If `A` is a finite set of sites and a finite
sequence of legal topplings topples every site of `A` at least once, then at the end of the sequence the sites of `A` hold
in total at least as many grains as there are edges of `ℤ^d` with both endpoints in `A`. (ii) Every sequence of legal
topplings has length at most `n³/(2d)`. (iii) Two finite sequences of legal topplings that both end in stable sandpiles
topple each site the same number of times.

(reading: (i) and (iii) are those of `l_finite_source_topplings`, word for word in the book and in Lean. (ii) has two
conjuncts, one for each kind of sequence. A finite sequence of legal topplings is a list `l` with `IsLegal`, its length is
`l.length`, and "at most `n³/(2d)`" is `2 * d * l.length ≤ n ^ 3` in `ℕ`, which for `d ≥ 1` is the same as
`l.length ≤ n³/(2d)` with the division of real numbers, and also with the division of `ℕ`, rounded down. An infinite
sequence has no length at most `n³/(2d)`, so for it (ii) says that there is none: no sequence `s` of sites has all its
finite initial segments legal, the (ii) of `l_finite_source_topplings`. The second conjunct follows from the first, an
initial segment of length greater than `n³/(2d)` being a legal list; it is kept so that the two conjuncts together read
"every sequence" for finite and for infinite sequences, and so that this statement contains the earlier one.) -/
def l_finite_source_topplings_v2 : Prop :=
  ∀ d : ℕ, ∀ hd : 1 ≤ d, ∀ n : ℕ, 1 ≤ n →
    (∀ (A : Finset (Fin d → ℤ)) (l : List (zd d).NonSink),
      (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l → (∀ x ∈ A, 0 < zdCnt l x) →
        ((A.sym2.filter (· ∈ (zdGraph d).edgeSet)).card : ℤ) ≤
          ∑ x ∈ A, (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨x, zd_deg_ne_zero hd x⟩) ∧
    ((∀ l : List (zd d).NonSink, (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l → 2 * d * l.length ≤ n ^ 3) ∧
      ¬ ∃ s : ℕ → (zd d).NonSink, ∀ t, (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) ((List.range t).map s)) ∧
    ∀ l l' : List (zd d).NonSink,
      (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l →
      (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l) →
      (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l' →
      (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l') →
        ∀ x : Fin d → ℤ, zdCnt l x = zdCnt l' x

/-- `p.abelian-ball-bounds` (65beea4 line 489, statement lines 488-497): let `d ≥ 2` and `n ≥ 1` be integers and
`0 < a < d`. Start the abelian sandpile on `ℤ^d` with `n` grains at `0` and no grains elsewhere, let `S_n` be the set of sites
that topple when it is stabilized by legal topplings, and let `r = (n/ω_d)^{1/d}`. There are constants `c = c(d) > 0` and
`C = C(d, a) > 0` with `𝔹^∙_{(2d-1)^{-1/d} r - c} ⊆ S_n ⊆ 𝔹^∙_{a^{-1/d} r + C}`.

(reading: `S_n = {x | 0 < zdCnt l x}` for a legal sequence `l` ending in a stable sandpile, and the inclusions are claimed
for every such `l` (one exists by `zd_stabilize_delta`, and all of them topple the same sites by
`l.finite-source-topplings` (iii), line 436). `r` is `pointSourceRadius d n`. `c` is chosen after `d` and before `a`;
`C` after `a`.) -/
def p_abelian_ball_bounds : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → a < d → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ l : List (zd d).NonSink,
      (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l →
      (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l) →
        zdBall d ((2 * d - 1 : ℝ) ^ (-(1 / (d : ℝ))) * pointSourceRadius d n - c) ⊆ {x | 0 < zdCnt l x} ∧
          {x | 0 < zdCnt l x} ⊆ zdBall d (a ^ (-(1 / (d : ℝ))) * pointSourceRadius d n + C)

end LaplacianGrowth.Book.Statement
