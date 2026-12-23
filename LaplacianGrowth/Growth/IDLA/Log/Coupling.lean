import LaplacianGrowth.Growth.IDLA.Log.Statements
import LaplacianGrowth.Potential.ExitDistribution

/-!
# Internal DLA: the coupling with the process paused outside a set

Internal DLA and internal DLA paused outside `D`, driven by the same walks, agree as long as no particle has been
paused (`logNoPause_holds`). At the first pause the cluster gains the site of the pause, which lies on the outer
boundary of `D` (`logFirstPause_holds`). Both statements hold for every choice of the walks.
-/

namespace LaplacianGrowth.IDLALog

/-- As long as no particle has been paused, the paused process is internal DLA. -/
theorem logNoPause_holds : LogNoPauseStatement := by
  intro d D ω n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro h
    have hrun := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hn := h n n.lt_succ_self
    unfold pausedRunExit at hn
    simp only [pausedRun, idlaCluster]
    rw [if_pos hn, hrun]

/-- At the first pause the cluster gains the site of the pause, which lies on the outer boundary of `D`. -/
theorem logFirstPause_holds : LogFirstPauseStatement := by
  intro d D h0 ω i h hi
  have hrun := logNoPause_holds d D ω i h
  refine ⟨?_, hi, ?_⟩
  · simp only [idlaCluster, pausedRunExit, hrun]
  -- the walk has made at least one step, from a settled site to the site of the pause
  unfold pausedRunExit exitSite at hi ⊢
  set p := (zd d).walkPath (0 : Fin d → ℤ) (ω i) with hp
  set A : Set (Fin d → ℤ) := ↑(pausedRun d D (fun _ => 0) ω i) with hA
  obtain ⟨m, hm⟩ : ∃ m, (Digraph.hitTime Aᶜ p).toNat = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => hi ?_
    rw [h]
    exact h0
  rw [hm] at hi ⊢
  have hfin : Digraph.hitTime Aᶜ p ≠ ⊤ := fun h => by simp [h] at hm
  have hmem : p m ∈ A := by
    by_contra hc
    have hle := Digraph.hitT_le_of_mem Aᶜ p m hc
    have := ENat.toNat_le_toNat hle (ENat.coe_ne_top m)
    rw [ENat.toNat_coe] at this
    omega
  have hd : 1 ≤ d := by
    refine Nat.one_le_iff_ne_zero.2 fun hd0 => hi ?_
    subst hd0
    rw [Subsingleton.elim (p (m + 1)) 0]
    exact h0
  exact ⟨p m, pausedRun_subset _ _ _ _ hmem, ExitDistribution.walkPath_adj hd 0 (ω i) m⟩

end LaplacianGrowth.IDLALog
