import LaplacianGrowth.Rotor.Aligned.Assembly
import LaplacianGrowth.Rotor.Aligned.Cylinder
import LaplacianGrowth.Rotor.Aligned.Deviation
import LaplacianGrowth.Rotor.Aligned.LimitBounds
import LaplacianGrowth.Rotor.Aligned.LimitClose
import LaplacianGrowth.Rotor.Aligned.LimitCompact
import LaplacianGrowth.Rotor.Aligned.LimitEquation
import LaplacianGrowth.Rotor.Aligned.LimitSupport
import LaplacianGrowth.Rotor.Aligned.LimitTrace
import LaplacianGrowth.Rotor.Aligned.LimitUnique
import LaplacianGrowth.Rotor.Aligned.Root
import LaplacianGrowth.Rotor.Aligned.SlabFlux
import LaplacianGrowth.Rotor.Aligned.SlabOuter
import LaplacianGrowth.Rotor.Aligned.Summation

/-!
# Constant-distance circularity of the aligned rotor aggregation

The root theorem with every one of its hypotheses proved: the radial error of the aggregate of `n` walkers from
the origin, with all rotors aligned at the start, is bounded by a constant that does not depend on `n`.
-/

namespace AlignedRotor

/-- **A limit exists** at the scale of the radial error. -/
theorem LimitExists_holds : LimitExists :=
  LimitExists_of LimitBounds_holds LimitCompact_holds LimitEquation_holds LimitSupport_holds LimitClose_holds
    LimitTrace_holds

/-- **Boundary limit**: a sequence of aggregates as in `BoundaryLimit` does not exist. -/
theorem BoundaryLimit_holds : BoundaryLimit :=
  boundaryLimit_of LimitExists_holds LimitUnique_holds

/-- **The flux through a slab**: the average of the error of a periodic solution. -/
theorem SlabFlux_holds : SlabFlux := SlabFlux_of SlabOuter_holds

/-- **The cylinder lemma.** -/
theorem CylinderLemma_holds : CylinderLemma := CylinderLemma_of SlabFlux_holds

/-- **The estimate on long intervals of depths.** -/
theorem LongInterval_holds : LongInterval := LongInterval_of_slabFlux SlabFlux_holds

/-- **Constant-distance circularity**: the radial error is bounded by a constant. -/
theorem alignedCircularity_holds : alignedCircularity :=
  alignedCircularity_of deviationBasic_holds aggregateExists_holds smallNumber_holds deviationPoly_holds SlopeLog_holds
    AffineApprox_holds LongInterval_holds Summation_holds BoundaryLimit_holds

end AlignedRotor

