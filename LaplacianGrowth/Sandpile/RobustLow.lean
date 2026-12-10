import LaplacianGrowth.Sandpile.GrowthRates
import LaplacianGrowth.Sandpile.RobustTest

/-!
# `l.robust-low-background`

`chapter-sandpile.tex`, lines 1945-1953: a sandpile `η ≤ 2d - 2` on `ℤ^d` is robust. By `l.lemma:robust-test` (b) it suffices
that `η + n δ_0` stabilizes for every `n`, which is `p.compact-growth-sandpile` (a) with `b = 2d - 2` (`zd_growth_rates`).
-/

namespace LaplacianGrowth

theorem zd_robust_low_background (d : ℕ) (hd : 1 ≤ d) (η : (Fin d → ℤ) → ℤ) (hη : ∀ x, η x ≤ 2 * (d : ℤ) - 2) :
    (zd d).IsRobust (zdSandpile η) := by
  classical
  obtain ⟨_, _, hc⟩ := zd_growth_rates d hd
  obtain ⟨C, hC⟩ := hc (2 * (d : ℤ) - 2) (by omega) le_rfl
  have hdeg : (zd d).deg 0 ≠ 0 := by rw [zd_deg]; omega
  refine (Digraph.isRobust_iff_stabilizes_add_single (zd d) (zd_isStronglyConnected d) ⟨0, hdeg⟩
    (zdSandpile η)).2 fun n => ?_
  have h := (hC η hη).1 n
  have e : zdSandpile η + Pi.single (⟨0, hdeg⟩ : (zd d).NonSink) (n : ℤ) =
      zdSandpile (η + Pi.single 0 (n : ℤ)) := by
    funext v
    by_cases hv : v = ⟨0, hdeg⟩
    · subst hv
      simp [zdSandpile]
    · have : v.1 ≠ 0 := fun h => hv (Subtype.ext h)
      simp [zdSandpile, hv, this]
  rw [e]
  exact h

end LaplacianGrowth
