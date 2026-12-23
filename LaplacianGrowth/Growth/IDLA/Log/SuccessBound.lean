import LaplacianGrowth.Growth.IDLA.Log.Cut

/-!
The success of one trial: from a site of the middle level of a sparse shell, a trial succeeds with probability at most
`1/16`.

A walk that succeeds leaves the occupied sites of the shell only when it leaves the shell, so it exits that finite set
outside the shell. The bound is then the one that the shell estimate `LogShellBound` gives for this exit.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLALog

namespace SuccessBound

variable {d : ℕ}

lemma finite_logShell (L : ℤ) (h : ℕ) : (logShell d L h).Finite := by
  refine (Set.Finite.pi fun _ : Fin d => Set.finite_Icc (-L) L).subset fun x hx i _ => ?_
  exact abs_le.1 (hx.1 i)

/-- On success, the walk exits the occupied sites of the shell at a site outside the shell. -/
lemma exitSite_notMem (k : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ × ℕ) (p : ℕ → Fin d → ℤ)
    (hp : logSuccess d k O s p) : exitSite (O ∩ logShellAt d k s) p ∉ logShellAt d k s := by
  set S := logShellAt d k s with hS
  have hlt : Digraph.hitTime Sᶜ p < Digraph.hitTime (S \ O) p := hp
  obtain ⟨n, hn, hτ⟩ := Digraph.hitT_attain Sᶜ p (ne_top_of_lt hlt)
  have hexit : Digraph.hitTime (O ∩ S)ᶜ p = n := by
    refine (Digraph.hitT_eq_nat_iff _ p n).2 ⟨fun h => hn h.2, fun m hm => ?_⟩
    have hmS : p m ∈ S := not_not.1 (((Digraph.hitT_eq_nat_iff _ p n).1 hτ).2 m hm)
    have hmO : p m ∈ O := by
      by_contra hc
      have h1 : Digraph.hitTime (S \ O) p ≤ (m : ℕ∞) := Digraph.hitT_le_of_mem _ p m ⟨hmS, hc⟩
      have h2 : (m : ℕ∞) < (n : ℕ∞) := by exact_mod_cast hm
      rw [hτ] at hlt
      exact lt_irrefl _ (hlt.trans_le (h1.trans h2.le))
    exact fun h => h ⟨hmO, hmS⟩
  unfold exitSite
  rw [hexit]
  exact hn

end SuccessBound

/-- From a site of the middle level of a sparse shell, a trial succeeds with probability at most `1/16`. -/
theorem logSuccessBound_holds (d : ℕ) : LogSuccessBound d := by
  intro h₀ hsh k s hs _ O hcard y hy
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hfin : (O ∩ logShellAt d k s).Finite :=
    (SuccessBound.finite_logShell (3 * k - s.1 : ℤ) s.2).subset Set.inter_subset_right
  have hF : (hfin.toFinset : Set (Fin d → ℤ)) = O ∩ logShellAt d k s := hfin.coe_toFinset
  have hbound := hsh (3 * k - s.1 : ℤ) s.2 hs hfin.toFinset (by rw [hF]; exact Set.inter_subset_right)
    (by rwa [← Set.ncard_eq_toFinset_card _ hfin]) y hy.1 hy.2
  rw [hF] at hbound
  have hle : driverLaw {ω | exitSite (O ∩ logShellAt d k s) ((zd d).walkPath y ω) ∉ logShellAt d k s} ≤ 16⁻¹ := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.inv_ne_top.2 (by norm_num)), ENNReal.toReal_inv]
    exact hbound.trans_eq (by norm_num)
  exact (measure_mono fun ω hω => SuccessBound.exitSite_notMem k O s _ hω).trans hle

end LaplacianGrowth.IDLALog
