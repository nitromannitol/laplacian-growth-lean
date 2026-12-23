import LaplacianGrowth.Growth.IDLA.Log.Cut
import LaplacianGrowth.Growth.IDLA.Log.Statements

/-!
How the two final statements follow from the parts of the proof. Each hypothesis of `idlaLog_of_pieces` is the
statement of one part; an arrow says which other statements that part may use. The parts are proved in the other files
of this folder, and `Final.lean` states the two results without hypotheses. The file also derives the estimate for the
product of the trials and the statement about the settling site from the lemmas of `Cut.lean`.
-/

namespace LaplacianGrowth.IDLALog

/-- The product of the trials has mean at most one, from the five lemmas of the cut. -/
theorem trials_of_cut (a1 : ∀ d, LogMeasurableTrials d)
    (a2 : ∀ d, 2 ≤ d → LogSuccessBound d) (a3 : ∀ d, 2 ≤ d → LogMiddleStep d)
    (a4 : ∀ d, 2 ≤ d → LogFirstVisit d) (a5 : ∀ d, LogParticles d) :
    LogMeasurableTrialsStatement ∧ LogMeasurableProdStatement ∧ LogTrialsStatement :=
  ⟨fun d k O L => measurable_logTrials_of (a1 d) k O L,
    fun d k a O x L N => measurable_logProd_of (a1 d) (a5 d) k a O x L N,
    fun d hd h₀ hsh k L hL O hO x N =>
      log_trials_of (a1 d) (a2 d hd) (a3 d hd) (a4 d hd) (a5 d) hd h₀ hsh k L hL O hO x N⟩

/-- The trials and the settling site, from the two lemmas of the cut. -/
theorem link_of_cut (b1 : ∀ d, 2 ≤ d → LogReach d) (b2 : ∀ d, 2 ≤ d → LogAfterExit d) : LogLinkStatement :=
  fun d k hd O L hL h1 p hstep h0 t ht => log_link_of (b1 d hd) (b2 d hd) k hd O L hL h1 p hstep h0 t ht

/-- Both final statements from the pieces. -/
theorem idlaLog_of_pieces
    (product : LogProductStatement) (survival : LogSurvivalStatement)
    (green : LogSurvivalStatement → LogGreenStatement) (gap : LogGapStatement)
    (inner : LogProductStatement → LogGreenStatement → LogGapStatement → LogInnerStatement)
    (shell : LogShellStatement) (greedy : LogGreedyStatement)
    (a1 : ∀ d, LogMeasurableTrials d)
    (a2 : ∀ d, 2 ≤ d → LogSuccessBound d) (a3 : ∀ d, 2 ≤ d → LogMiddleStep d)
    (a4 : ∀ d, 2 ≤ d → LogFirstVisit d) (a5 : ∀ d, LogParticles d)
    (b1 : ∀ d, 2 ≤ d → LogReach d) (b2 : ∀ d, 2 ≤ d → LogAfterExit d)
    (tentacle : LogShellStatement → LogGreedyStatement → LogMeasurableTrialsStatement → LogMeasurableProdStatement →
      LogTrialsStatement → LogLinkStatement → LogTentacleStatement)
    (pole : LogGreenStatement → LogPoleStatement)
    (noPause : LogNoPauseStatement) (firstPause : LogFirstPauseStatement)
    (thin : LogFirstPauseStatement → LogThinBoundStatement)
    (full : LogProductStatement → LogPoleStatement → LogFirstPauseStatement → LogFullBoundStatement)
    (final : LogInnerStatement → LogTentacleStatement → LogNoPauseStatement → LogFirstPauseStatement →
      LogThinBoundStatement → LogFullBoundStatement → IdlaLogStatement)
    (almostSure : IdlaLogStatement → IdlaLogAsStatement) : IdlaLogStatement ∧ IdlaLogAsStatement := by
  have hgreen := green survival
  obtain ⟨m1, m2, htrials⟩ := trials_of_cut a1 a2 a3 a4 a5
  have h := final (inner product hgreen gap)
    (tentacle shell greedy m1 m2 htrials (link_of_cut b1 b2)) noPause firstPause (thin firstPause)
    (full product (pole hgreen) firstPause)
  exact ⟨h, almostSure h⟩

end LaplacianGrowth.IDLALog
