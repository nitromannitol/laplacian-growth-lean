import LaplacianGrowth.Lattice.Basic

/-!
# The piecewise quadratic functions `ν_a` and `ν_{n,a}`

`chapter-divisible-zd-scaling.tex`, exercise `x.sampled-continuum-odometer`, lines 697-704 and 713: for `a ≥ 0`
the function `ν_a : ℝ → ℝ` of eq. `piecewisequadratic`, and for an integer `n ≥ 1` its sample
`ν_{n,a}(x) = n² ν_a(x/n)` on `ℤ`.
-/

namespace LaplacianGrowth

/-- `ν_a` (book eq. `piecewisequadratic`, lines 697-704): `1 + a - x²/2` for `|x| ≤ 1`, `(2 - |x|)²/2 + a (2 - |x|)`
for `1 < |x| ≤ 2`, and `0` for `|x| > 2`. -/
noncomputable def sampledNu (a : ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 1 + a - x ^ 2 / 2 else if |x| ≤ 2 then (2 - |x|) ^ 2 / 2 + a * (2 - |x|) else 0

/-- `ν_{n,a}(x) = n² ν_a(x/n)` for `x ∈ ℤ` (book line 713). -/
noncomputable def sampledNuScaled (n : ℕ) (a : ℝ) (x : ℤ) : ℝ := (n : ℝ) ^ 2 * sampledNu a ((x : ℝ) / n)

/-- `ν_a ≥ 0` for `a ≥ 0`. -/
theorem sampledNu_nonneg (a : ℝ) (ha : 0 ≤ a) (x : ℝ) : 0 ≤ sampledNu a x := by
  unfold sampledNu
  split_ifs with h1 h2
  · have hx := abs_le.1 h1
    have hsq : 0 ≤ (1 - x) * (1 + x) := mul_nonneg (by linarith [hx.2]) (by linarith [hx.1])
    nlinarith [hsq]
  · have h3 : 0 ≤ 2 - |x| := by linarith
    have h4 := mul_nonneg ha h3
    have h5 := sq_nonneg (2 - |x|)
    linarith
  · exact le_rfl

/-- `ν_{n,a} ≥ 0` since `ν_a ≥ 0` (solution of `x.sampled-continuum-odometer`, line 2902). -/
theorem sampledNuScaled_nonneg (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (x : ℤ) : 0 ≤ sampledNuScaled n a x :=
  mul_nonneg (sq_nonneg _) (sampledNu_nonneg a ha _)

end LaplacianGrowth
