import LaplacianGrowth.Book.Statements.ContinuousPotential
import LaplacianGrowth.Continuum.Planar

/-!
# `l.harmonic-holomorphic-composition` (book pin `65beea4`, `chapter-continuous-potential-theory.tex`)

The Book statement of Lemma `l.harmonic-holomorphic-composition` (lines 415-423), proved from the library
(`LaplacianGrowth.Continuum.Planar`, the subsection `ss.planar-harmonic`, lines 377-410).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `l.harmonic-holomorphic-composition` (65beea4 lines 415-423;
`LaplacianGrowth.Continuum.Planar.isMVHarmonicOn_comp`): let `Ω₁, Ω₂ ⊂ ℂ` be open. If `u` is harmonic on `Ω₂` and
`ψ : Ω₁ → Ω₂` is holomorphic, then `u ∘ ψ` is harmonic on `Ω₁`. Near each `z`, `u = Re φ` on a ball about `ψ(z)` for a
holomorphic `φ` (lines 397-410), so `u ∘ ψ = Re(φ ∘ ψ)` is harmonic near `z` (lines 379-389). -/
theorem l_harmonic_holomorphic_composition : Statement.l_harmonic_holomorphic_composition :=
  fun _ _ h₁ h₂ _ hu _ hψ hmaps => Planar.isMVHarmonicOn_comp h₁ h₂ hu hψ hmaps

end LaplacianGrowth.Book
