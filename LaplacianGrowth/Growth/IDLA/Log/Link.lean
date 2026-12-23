import LaplacianGrowth.Growth.IDLA.Log.Root

/-!
Internal DLA, logarithmic fluctuations: how the trials of one walk are related to the site where it settles. Both
lemmas are deterministic: they speak of one path and its hitting times. Together they give `LogLinkStatement`.
-/

namespace LaplacianGrowth.IDLALog

open Digraph RotorAggregate

/-- One step of the walk changes the absolute value of each coordinate by at most one. -/
theorem abs_le_abs_add_one {d : ℕ} {x y : Fin d → ℤ} (h : (zd d).Adj x y) (i : Fin d) :
    |x i| ≤ |y i| + 1 ∧ |y i| ≤ |x i| + 1 := by
  have h1 : |x i - y i| ≤ 1 :=
    (Finset.single_le_sum (f := fun j => |x j - y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans_eq
      ((zd_adj_iff d x y).1 h)
  have h2 := abs_sub_abs_le_abs_sub (x i) (y i)
  have h3 := abs_sub_abs_le_abs_sub (y i) (x i)
  rw [abs_sub_comm (y i)] at h3
  omega

/-- A walk that starts no deeper than the shell `s` and settles past it has the trial of `s`; if the trial takes place
and the walk does not settle in the shell, the trial succeeds. -/
theorem logReach_holds (d : ℕ) : LogReach d := by
  intro k O s hs p hstep h0 t ht
  -- if `p t` is past the shell, the walk has been on the middle level by time `t`
  have reach : p t ∈ zdCube d 0 (3 * k - s.1 - s.2) → logReached d k O s p := by
    intro hpt
    set m : ℤ := (3 * k - s.1 : ℤ) - (s.2 / 2 : ℕ) with hm
    have ht' : ∀ i, |p t i| ≤ m := fun i => by
      have := (mem_zdCube.1 hpt) i
      simp only [Pi.zero_apply, sub_zero] at this
      omega
    have hex : ∃ n, ∀ i, |p n i| ≤ m := ⟨t, ht'⟩
    classical
    have hspec := Nat.find_spec hex
    have hle : Nat.find hex ≤ t := Nat.find_min' hex ht'
    have hmid : p (Nat.find hex) ∈ logMid d k s := by
      refine ⟨hspec, ?_⟩
      rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with hn | hn
      · obtain ⟨i, hi⟩ := h0
        have h1 := hspec i
        rw [hn] at h1 ⊢
        exact ⟨i, by omega⟩
      · have hprev := Nat.find_min hex (show (Nat.find hex).pred < Nat.find hex by omega)
        push Not at hprev
        obtain ⟨i, hi⟩ := hprev
        have h1 := (abs_le_abs_add_one (hstep (Nat.find hex).pred) i).1
        rw [← Nat.succ_eq_add_one, ← hn] at h1
        have h2 := hspec i
        exact ⟨i, by omega⟩
    have hhit : hitTime (logMid d k s) p ≤ (t : ℕ∞) := (hitT_le_of_mem _ p _ hmid).trans (by exact_mod_cast hle)
    exact ⟨ne_top_of_le_ne_top (ENat.coe_ne_top t) hhit, hhit.trans_eq ht.symm⟩
  refine ⟨reach, fun hr hpt => ?_⟩
  obtain ⟨M, -, hM⟩ := hitT_attain _ p hr.1
  have hMt : M ≤ t := by
    have := hr.2
    rw [hM, ht] at this
    exact_mod_cast this
  have hq : logAfter (logMid d k s) p = fun n => p (M + n) := by
    funext n
    simp [logAfter, hM]
  rw [hq]
  unfold logSuccess
  -- the walk leaves the shell by time `t`, and before that it is on occupied sites
  have hout : p (M + (t - M)) ∈ (logShellAt d k s)ᶜ := by rwa [Nat.add_sub_cancel' hMt]
  have hle := hitT_le_of_mem (logShellAt d k s)ᶜ (fun n => p (M + n)) (t - M) hout
  obtain ⟨e, he, heq⟩ :=
    hitT_attain (logShellAt d k s)ᶜ (fun n => p (M + n)) (ne_top_of_le_ne_top (ENat.coe_ne_top _) hle)
  have het : e ≤ t - M := by
    rw [heq] at hle
    exact_mod_cast hle
  rw [heq]
  refine (lt_hitTime_iff _ _ e).2 fun n hn hmem => ?_
  rcases hn.lt_or_eq with hlt | rfl
  · exact ((hitT_eq_nat_iff _ _ _).1 ht).2 (M + n) (by omega) hmem.2
  · exact he hmem.1

/-- After a successful trial the rest of the path is again a walk, starts no deeper than the shell ends, and settles at
the same site. -/
theorem logAfterExit_holds (d : ℕ) : LogAfterExit d := by
  intro k O s hh _ p hstep t ht hr hsu p' hp'
  obtain ⟨M, hMmid, hM⟩ := hitT_attain _ p hr.1
  have hMt : M ≤ t := by
    have := hr.2
    rw [hM, ht] at this
    exact_mod_cast this
  have hq : logAfter (logMid d k s) p = fun n => p (M + n) := by
    funext n
    simp [logAfter, hM]
  rw [hq] at hsu hp'
  unfold logSuccess at hsu
  obtain ⟨e, -, heq⟩ := hitT_attain (logShellAt d k s)ᶜ (fun n => p (M + n)) (ne_top_of_lt hsu)
  have hin := ((hitT_eq_nat_iff _ _ _).1 heq).2
  have htO := (hitT_eq_nat_iff _ _ _).1 ht
  -- the walk leaves the shell no later than it settles
  have hMe : M + e ≤ t := by
    by_contra hcon
    have hmem : p (M + (t - M)) ∈ logShellAt d k s \ O := by
      refine ⟨not_not.1 (hin (t - M) (by omega)), ?_⟩
      rw [Nat.add_sub_cancel' hMt]
      exact htO.1
    have h1 := hitT_le_of_mem (logShellAt d k s \ O) (fun n => p (M + n)) (t - M) hmem
    have h2 := hsu.trans_le h1
    rw [heq] at h2
    have h3 : e < t - M := by exact_mod_cast h2
    omega
  have hp'' : p' = fun n => p (M + e + n) := by
    rw [hp']
    funext n
    simp [logAfter, heq, Nat.add_assoc]
  subst hp''
  -- the start on the middle level is in the shell, so the walk makes at least one step before it leaves
  have he0 : e ≠ 0 := by
    rintro rfl
    have h1 := ((hitT_eq_nat_iff _ _ _).1 heq).1
    obtain ⟨hle, i, hi⟩ := hMmid
    exact h1 ⟨fun j => (hle j).trans (by omega), i, by simp only [Nat.add_zero]; omega⟩
  obtain ⟨-, i, hi⟩ : p (M + (e - 1)) ∈ logShellAt d k s := not_not.1 (hin (e - 1) (by omega))
  refine ⟨fun n => hstep (M + e + n), ⟨i, ?_⟩, t - (M + e), ?_, ?_⟩
  · have h1 := (abs_le_abs_add_one (hstep (M + (e - 1))) i).1
    rw [show M + (e - 1) + 1 = M + e + 0 by omega] at h1
    change _ ≤ |p (M + e + 0) i|
    omega
  · refine (hitT_eq_nat_iff _ _ _).2 ⟨?_, fun j hj => htO.2 (M + e + j) (by omega)⟩
    rw [Nat.add_sub_cancel' hMe]
    exact htO.1
  · exact congrArg p (Nat.add_sub_cancel' hMe)

/-- A walk gets a factor `4` for every shell that it passes and at least `1/2` for the shell in which it settles. -/
theorem logLink_holds : LogLinkStatement :=
  link_of_cut (fun d _ => logReach_holds d) (fun d _ => logAfterExit_holds d)

end LaplacianGrowth.IDLALog
