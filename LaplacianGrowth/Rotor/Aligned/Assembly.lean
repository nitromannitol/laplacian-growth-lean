import LaplacianGrowth.Rotor.Aligned.AffineApprox
import LaplacianGrowth.Rotor.Aligned.Cauchy
import LaplacianGrowth.Rotor.Aligned.ChartEquation
import LaplacianGrowth.Rotor.Aligned.Interior
import LaplacianGrowth.Rotor.Aligned.LocalEnergy
import LaplacianGrowth.Rotor.Aligned.Reflection
import LaplacianGrowth.Rotor.Aligned.Representation
import LaplacianGrowth.Rotor.Aligned.SlopeLog
import LaplacianGrowth.Rotor.Aligned.WeakEstimate
import LaplacianGrowth.Rotor.Aligned.WeakEstimateChart

/-!
Conditional theorems whose hypotheses have all been proved, stated without hypotheses.
-/

namespace AlignedRotor

theorem InteriorAffine_holds : InteriorAffine :=
  InteriorAffine_of CauchyPotential_holds CauchyLocal_holds weakHarmonic_holds

theorem Representation_holds : Representation :=
  Representation_of ChartEquation_holds CauchyPotential_holds poissonHalfPlane_holds oddReflection_holds

theorem SlopeLog_holds : SlopeLog := SlopeLog_of Representation_holds CauchyLog_holds

theorem LocalEnergy_holds : LocalEnergy := LocalEnergy_of Representation_holds CauchyLocal_holds

theorem WeakEstimate_holds : WeakEstimate := WeakEstimate_of LocalEnergy_holds

theorem WeakEstimateChart_holds : WeakEstimateChart := WeakEstimateChart_of WeakEstimate_holds

theorem AffineApprox_holds : AffineApprox :=
  AffineApprox_of Representation_holds WeakEstimateChart_holds CauchyAffine_holds

end AlignedRotor
