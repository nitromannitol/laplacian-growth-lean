import LaplacianGrowth.Growth.IDLA.Log.FirstVisit
import LaplacianGrowth.Growth.IDLA.Log.Greedy
import LaplacianGrowth.Growth.IDLA.Log.Measurable
import LaplacianGrowth.Growth.IDLA.Log.MiddleStep
import LaplacianGrowth.Growth.IDLA.Log.Particles
import LaplacianGrowth.Growth.IDLA.Log.Root
import LaplacianGrowth.Growth.IDLA.Log.Shell
import LaplacianGrowth.Growth.IDLA.Log.SuccessBound
import LaplacianGrowth.Growth.IDLA.Log.Tentacle

/-!
The product of the trials has mean at most one, and the estimate on thin tentacles.
-/

namespace LaplacianGrowth.IDLALog

/-- The product of the trials of one walk is measurable in the path. -/
theorem logMeasurableTrialsStatement_holds : LogMeasurableTrialsStatement :=
  (trials_of_cut logMeasurableTrials_holds (fun d _ => logSuccessBound_holds d) (fun d _ => logMiddleStep_holds d)
    (fun d _ => logFirstVisit_holds d) logParticles_holds).1

/-- The product of the trials over all particles is measurable. -/
theorem logMeasurableProdStatement_holds : LogMeasurableProdStatement :=
  (trials_of_cut logMeasurableTrials_holds (fun d _ => logSuccessBound_holds d) (fun d _ => logMiddleStep_holds d)
    (fun d _ => logFirstVisit_holds d) logParticles_holds).2.1

/-- The product of the trials over all particles has mean at most one. -/
theorem logTrialsStatement_holds : LogTrialsStatement :=
  (trials_of_cut logMeasurableTrials_holds (fun d _ => logSuccessBound_holds d) (fun d _ => logMiddleStep_holds d)
    (fun d _ => logFirstVisit_holds d) logParticles_holds).2.2

/-- No thin tentacles: a walk of internal DLA rarely reaches deep into a cube in which few sites are occupied. -/
theorem logTentacle_holds : LogTentacleStatement :=
  logTentacle_of logShell_holds logGreedy_holds logMeasurableProdStatement_holds logTrialsStatement_holds

end LaplacianGrowth.IDLALog
