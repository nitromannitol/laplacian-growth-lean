import LaplacianGrowth.Growth.DivisibleScaling.PointSourceObstacle

/-!
# `l.idla-fn-quadratic`: a solution of the point source Poisson problem on a ball grows quadratically

`chapter-idla-single-source.tex` (pin `65beea4`), statement lines 179-197, proof lines 199-211. Line numbers below are
lines of that file.

Let `d ≥ 2` and `η > 0`. For a real `n ≥ 1` with `r = (n/ω_d)^{1/d} > η`, `B = 𝔹_{r-η}`, and `f` with `Δf = 1 - n δ₀` in
`B` and `f = 0` on `∂B`, the bound `f(z) ≥ (r - |z|)²/(8d) - C` holds for `z ∈ B`, with `C = C(η, d)` (lines 181-196):
`idla_fn_quadratic`. The radius `r` is `pointSourceRadius d n`, which is `(n/ω_d)^{1/d}` by definition.

The proof follows the book's (lines 200-210), one lemma per step:

* `F = γ_r - γ` solves `ΔF = 1 - n δ₀` on all of `ℤ^d` (lines 200-203):
  `laplacian_pointSourceReference_sub_obstacle`, from `Δγ = n δ₀ - 1` (`laplacian_pointSourceObstacle`, which is
  `Δ|x|² = 2d` and `Δ𝒢 = -δ₀`).
* every `x ∈ ∂B` has `r - η ≤ |x| < r - η + 1`, so it lies in `𝔹_{r+b} ∖ 𝔹_{r-b}` with `b = η + 1` (line 204):
  `mem_annulus_of_mem_outerBoundary`; then `l.pointsourceobstacle` (ii) with `b = η + 1` gives `|F| ≤ C` on `∂B`
  (lines 204-206).
* the minimum principle (`l.discreteMP`, library form `zd_discreteMP`) for the discrete harmonic function `f - F`, at
  least `-C` on `∂B` (lines 206-208): `sub_le_of_harmonic_sub`, giving `f ≥ F - C` in `B`.
* `l.pointsourceobstacle` (iii), `F(z) ≥ (r - |z|)²/(8d) - C` for every `z ∈ ℤ^d` (lines 208-210), completes the proof.

The two constants called `C` in the book (lines 205 and 210) are kept apart: the constant of the lemma is the sum of the
constant of `l.pointsourceobstacle` (iii) and the constant of (ii) with `b = η + 1`.

Objects: `γ` is `pointSourceObstacle d n`, `γ_r` is `pointSourceReference d n`, `r` is `pointSourceRadius d n`
(`Growth/DivisibleScaling/Defs.lean`); `l.pointsourceobstacle` is `DivisibleScaling.pointsourceobstacle`
(`Growth/DivisibleScaling/PointSourceObstacle.lean`); `𝔹_ρ` is `zdBall d ρ`, `∂B` is `(zd d).outerBoundary B`, `|x|` is
`zdNorm x`, and `δ₀(x)` is `if x = 0 then 1 else 0`. As in the statement, `f` is a function on all of `ℤ^d` of
which only the values on `B ∪ ∂B` enter.
-/

namespace LaplacianGrowth.IDLA

open DivisibleScaling

variable {d : ℕ}

/-- Lines 200-203: `F = γ_r - γ` solves `ΔF = 1 - n δ₀` on all of `ℤ^d`, since `Δγ = n δ₀ - 1`
(`laplacian_pointSourceObstacle`, from `Δ|x|² = 2d` and `Δ𝒢 = -δ₀`) and `γ_r` is a constant. -/
theorem laplacian_pointSourceReference_sub_obstacle (hd : 2 ≤ d) (n : ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian (fun y => pointSourceReference d n - pointSourceObstacle d n y) x =
      1 - n * (if x = 0 then 1 else 0) := by
  have h0 : (zd d).laplacian (fun _ => pointSourceReference d n) x = 0 := by
    simp [Digraph.laplacian]
  rw [KilledGreen.laplacian_sub_apply (fun _ => pointSourceReference d n) (pointSourceObstacle d n) x, h0,
    laplacian_pointSourceObstacle hd]
  ring

/-- Line 204: every `x ∈ ∂B`, `B = 𝔹_{r-η}` with `r > η`, satisfies `r - η ≤ |x| < r - η + 1`
(`BallGreens.bdry_norm`), so `x ∈ 𝔹_{r+b} ∖ 𝔹_{r-b}` with `b = η + 1`, the set on which `l.pointsourceobstacle` (ii)
bounds `|γ_r - γ|` (lines 204-206). -/
theorem mem_annulus_of_mem_outerBoundary {r η : ℝ} (hη : 0 < η) (hr : η < r) {x : Fin d → ℤ}
    (hx : x ∈ (zd d).outerBoundary (zdBall d (r - η))) :
    x ∈ zdBall d (r + (η + 1)) \ zdBall d (r - (η + 1)) := by
  obtain ⟨h1, h2⟩ := BallGreens.bdry_norm (r - η) (by linarith) x hx
  refine ⟨show zdNorm x < r + (η + 1) by linarith, fun h => ?_⟩
  have h : zdNorm x < r - (η + 1) := h
  linarith

/-- Lines 206-208, the minimum principle step: if `f - F` is discrete harmonic in a finite set `A` and at least `-C` on
`∂A`, then `f ≥ F - C` in `A`. This is the minimum principle `l.discreteMP` (library form `zd_discreteMP`) applied to
`f - F`: every value of `f - F` in `A` is at least its value at some site of `∂A`. -/
theorem sub_le_of_harmonic_sub (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) {f F : (Fin d → ℤ) → ℝ} {C : ℝ}
    (hharm : ∀ x ∈ A, (zd d).laplacian (fun y => f y - F y) x = 0)
    (hbdry : ∀ x ∈ (zd d).outerBoundary A, -C ≤ f x - F x) :
    ∀ z ∈ A, F z - C ≤ f z := by
  intro z hz
  obtain ⟨-, hmp⟩ := zd_discreteMP d hd A hA ⟨z, hz⟩ (fun y => f y - F y) fun x hx => (hharm x hx).le
  obtain ⟨y, hy, hle⟩ := hmp z (Or.inl hz)
  have := hbdry y hy
  have hle : f y - F y ≤ f z - F z := hle
  linarith

/-- `l.idla-fn-quadratic` (statement lines 179-197, proof lines 199-211): let `d ≥ 2` and `η > 0`. There is a constant
`C = C(η, d)` such that for every real `n ≥ 1` with `r = (n/ω_d)^{1/d} > η` (`r = pointSourceRadius d n`) and every
`f` with `Δf = 1 - n δ₀` in `B = 𝔹_{r-η}` and `f = 0` on `∂B`, `f(z) ≥ (r - |z|)²/(8d) - C` for `z ∈ B`.

Proof (the book's, lines 200-210): `F = γ_r - γ` solves `ΔF = 1 - n δ₀` on `ℤ^d`
(`laplacian_pointSourceReference_sub_obstacle`, lines 200-203); on `∂B`, `|F| ≤ C_b` by `l.pointsourceobstacle` (ii)
with `b = η + 1` (`mem_annulus_of_mem_outerBoundary`, lines 204-206); so `f - F` is discrete harmonic in `B` and at least
`-C_b` on `∂B`, where `f = 0`, and the minimum principle gives `f ≥ F - C_b` in `B` (`sub_le_of_harmonic_sub`, lines
206-208); `l.pointsourceobstacle` (iii), `F(z) ≥ (r - |z|)²/(8d) - C₀`, completes the proof (lines 208-210), with
`C = C₀ + C_b`. -/
theorem idla_fn_quadratic (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ,
    ∀ n : ℝ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → η < r →
      ∀ f : (Fin d → ℤ) → ℝ,
        (∀ x ∈ zdBall d (r - η), (zd d).laplacian f x = 1 - n * (if x = 0 then 1 else 0)) →
        (∀ x ∈ (zd d).outerBoundary (zdBall d (r - η)), f x = 0) →
          ∀ z ∈ zdBall d (r - η), (r - zdNorm z) ^ 2 / (8 * d) - C ≤ f z := by
  obtain ⟨C₀, -, hii, hiii⟩ := pointsourceobstacle hd
  obtain ⟨Cb, hCb⟩ := hii (η + 1) (by linarith)
  refine ⟨C₀ + Cb, ?_⟩
  rintro n hn r rfl hr f hf hf0 z hz
  have hn0 : 0 < n := by linarith
  -- lines 200-203 and 206: `f - F` is discrete harmonic in `B`
  have hharm : ∀ x ∈ zdBall d (pointSourceRadius d n - η),
      (zd d).laplacian (fun y => f y - (pointSourceReference d n - pointSourceObstacle d n y)) x = 0 := by
    intro x hx
    rw [KilledGreen.laplacian_sub_apply f (fun y => pointSourceReference d n - pointSourceObstacle d n y) x, hf x hx,
      laplacian_pointSourceReference_sub_obstacle hd, sub_self]
  -- lines 204-207: `|F| ≤ C_b` on `∂B` by `l.pointsourceobstacle` (ii) with `b = η + 1`, and `f = 0` there
  have hbdry : ∀ x ∈ (zd d).outerBoundary (zdBall d (pointSourceRadius d n - η)),
      -Cb ≤ f x - (pointSourceReference d n - pointSourceObstacle d n x) := by
    intro x hx
    have hF := hCb n hn0 x (mem_annulus_of_mem_outerBoundary hη hr hx)
    rw [hf0 x hx]
    linarith [le_abs_self (pointSourceReference d n - pointSourceObstacle d n x)]
  -- lines 207-208: the minimum principle gives `f ≥ F - C_b` in `B`
  have hmin := sub_le_of_harmonic_sub (by omega) (PolynomialGrowth.finite_zdBall _) hharm hbdry z hz
  -- lines 208-210: `l.pointsourceobstacle` (iii)
  have h3 := hiii n hn0 z
  linarith

end LaplacianGrowth.IDLA
