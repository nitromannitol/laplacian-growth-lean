import LaplacianGrowth.Book.Statements.IDLALog
import LaplacianGrowth.Growth.IDLA.Log.Final

/-!
# `chapter-idla-log-temporary.tex`: logarithmic fluctuations of internal DLA

Proposed addition of December 2026. Proofs of the statements of `LaplacianGrowth/Book/Statements/IDLALog.lean`.
Library: `LaplacianGrowth/Growth/IDLA/Log/`.
-/

namespace LaplacianGrowth.Book

/-- `t_idla_log`. Library: `IDLALog.idlaLog_holds`. -/
theorem t_idla_log : Statement.t_idla_log := IDLALog.idlaLog_holds

/-- `c_idla_log_as`. Library: `IDLALog.idlaLogAs_holds`. -/
theorem c_idla_log_as : Statement.c_idla_log_as := IDLALog.idlaLogAs_holds

end LaplacianGrowth.Book
