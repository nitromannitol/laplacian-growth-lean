import LaplacianGrowth.Sandpile.RobustTest
import LaplacianGrowth.Sandpile.TopplingInfOften
import LaplacianGrowth.Sandpile.RobustCriteria
import LaplacianGrowth.Sandpile.IidExploding
import LaplacianGrowth.Sandpile.RobustLow
import LaplacianGrowth.Book.Statements.Sandpile

/-!
# `chapter-sandpile.tex`: robust sandpiles

Book statements `l.lemma:robust-test` and `l.lemma:toppling-inf-often-criteria`, proved from the library
(`LaplacianGrowth.Sandpile.RobustTest`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `l.lemma:robust-test`. -/
theorem l_lemma_robust_test : Statement.l_lemma_robust_test.{u} :=
  fun G hconn _ v =>
    ⟨fun η ξ hξ hfin => G.exists_legal_ge_add_single hconn v η ξ hξ hfin,
     fun η => G.isRobust_iff_stabilizes_add_single hconn v η⟩

/-- `l.lemma:toppling-inf-often-criteria`, successor with `[Nonempty V]`. -/
theorem l_lemma_toppling_inf_often_criteria_v2 : Statement.l_lemma_toppling_inf_often_criteria_v2.{u} :=
  fun G hE σ =>
    ⟨fun l hl hst => G.exists_vertex_never_topples hE σ l hl hst,
     fun hall => G.forall_exists_odometer_gt hE (G.toHeights σ) hall⟩

/-- `l.lemma:robust-criteria`. -/
theorem l_lemma_robust_criteria : Statement.l_lemma_robust_criteria :=
  fun _ hd η hη n hn0 hmono hshell =>
    zd_robust_criteria hd η hη n hn0 hmono fun x i h => hshell x i ((nrm_eq_iff hd x (n i)).1 h)

/-- `l.lemma:iid-exploding-2d`. -/
theorem l_lemma_iid_exploding_2d : Statement.l_lemma_iid_exploding_2d :=
  fun _ hp0 hp1 => iid_ae_isExplosive hp0 hp1

/-- `l.robust-low-background`. -/
theorem l_robust_low_background : Statement.l_robust_low_background :=
  fun d hd η hη => zd_robust_low_background d hd η hη

end LaplacianGrowth.Book
