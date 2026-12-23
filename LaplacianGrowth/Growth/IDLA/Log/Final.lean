import LaplacianGrowth.Growth.IDLA.Log.Coupling
import LaplacianGrowth.Growth.IDLA.Log.Full
import LaplacianGrowth.Growth.IDLA.Log.Gap
import LaplacianGrowth.Growth.IDLA.Log.Green
import LaplacianGrowth.Growth.IDLA.Log.Inner
import LaplacianGrowth.Growth.IDLA.Log.Main
import LaplacianGrowth.Growth.IDLA.Log.Pole
import LaplacianGrowth.Growth.IDLA.Log.Product
import LaplacianGrowth.Growth.IDLA.Log.Survival
import LaplacianGrowth.Growth.IDLA.Log.Thin
import LaplacianGrowth.Growth.IDLA.Log.Trials

/-!
# Internal DLA: logarithmic fluctuations

The two final statements without hypotheses: the bound with polynomially small failure probability (`idlaLog_holds`)
and its almost sure form (`idlaLogAs_holds`).
-/

namespace LaplacianGrowth.IDLALog

/-- The Green function of a ball: its maximum and its sum of squares. -/
theorem logGreen_holds : LogGreenStatement :=
  logGreen_of logSurvival_holds

/-- The Green function with its pole beyond a given site. -/
theorem logPole_holds : LogPoleStatement :=
  logPole_of logGreen_holds

/-- The inner bound. -/
theorem logInner_holds : LogInnerStatement :=
  logInner_of logProduct_holds logGreen_holds logGap_holds

/-- The bound for the first pause at a thin place. -/
theorem logThinBound_holds : LogThinBoundStatement :=
  logThinBound_of logFirstPause_holds

/-- The bound for the first pause at a full place. -/
theorem logFullBound_holds : LogFullBoundStatement :=
  logFullBound_of logProduct_holds logPole_holds logFirstPause_holds

/-- **Logarithmic fluctuations of internal DLA**, with polynomially small failure probability. -/
theorem idlaLog_holds : IdlaLogStatement :=
  idlaLog_of logInner_holds logTentacle_holds logNoPause_holds logFirstPause_holds logThinBound_holds
    logFullBound_holds

/-- **Logarithmic fluctuations of internal DLA**, the almost sure form. -/
theorem idlaLogAs_holds : IdlaLogAsStatement :=
  idlaLogAs_of idlaLog_holds

end LaplacianGrowth.IDLALog
