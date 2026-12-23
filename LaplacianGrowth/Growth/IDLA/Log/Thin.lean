import LaplacianGrowth.Growth.IDLA.Log.Coupling
import LaplacianGrowth.Growth.DivisibleScaling.AbelianBallBoundsCube

/-!
# Internal DLA: the first pause at a thin place

The probability that the first pause happens to particle `i`, namely at `z`, while the cluster has few sites near `z`,
is exponentially small in `m² / ℓ(r)` (`logThinBound_of`). This is the estimate for thin tentacles, used for the walks
of particles `0, …, i` shifted by `-z` and for a cube of radius of order `m`.
-/

namespace LaplacianGrowth.IDLALog

open MeasureTheory

namespace Thin

/-- Releasing the particles onto the empty set gives internal DLA. -/
theorem releaseRun_empty_eq {d : ℕ} (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (n : ℕ) :
    releaseRun d ∅ s ω n = ↑(idlaCluster d s ω n) := by
  induction n with
  | zero => simp [releaseRun, idlaCluster]
  | succ n ih => simp only [releaseRun, idlaCluster, ih, Finset.coe_insert]

/-- The event that the first pause happens to particle `i`, namely at `z`, in a thin place, is contained in the event of
the tentacle estimate for the walks started at `-z`. -/
theorem thin_subset {d : ℕ} {D : Set (Fin d → ℤ)} (h0 : (0 : Fin d → ℤ) ∈ D) {z : Fin d → ℤ} (hz : z ∉ D)
    {i k : ℕ} {rad bound b : ℝ} (hrad : Real.sqrt d * ((3 * k : ℕ) : ℝ) < rad) (hbound : bound ≤ b * (k : ℝ) ^ d) :
    logThin d D z i rad bound ⊆
      {ω | ω ∈ IDLA.Weak.visitsCube d 0 ∅ (fun _ => -z) (i + 1) k ∧
        ((releaseRun d ∅ (fun _ => -z) ω (i + 1) ∩ ↑(zdCube d 0 (3 * k))).ncard : ℝ) ≤ b * (k : ℝ) ^ d} := by
  rintro ω ⟨hfirst, hexit, -, hthin⟩
  have htr : ∀ n, releaseRun d ∅ (fun _ => -z) ω n = {w | w + z ∈ releaseRun d ∅ (fun _ => 0) ω n} := by
    intro n
    have h := IDLA.Weak.releaseRun_translate ∅ (fun _ => 0) ω z n
    simpa only [zero_sub, Set.mem_empty_iff_false, Set.setOf_false] using h
  have hrun := logNoPause_holds d D ω i hfirst
  have hwalk : (zd d).walkPath (-z) (ω i) = fun t => (zd d).walkPath 0 (ω i) t - z := by
    rw [← zero_sub]
    exact IDLA.Weak.walkPath_sub_fun 0 z (ω i)
  refine ⟨?_, ?_⟩
  · -- particle `i` is at `z` at the time when it leaves the cluster
    unfold pausedRunExit exitSite at hexit
    rw [hrun] at hexit
    set p := (zd d).walkPath (0 : Fin d → ℤ) (ω i) with hp
    set T := Digraph.hitTime (idlaCluster d (fun _ => 0) ω i : Set (Fin d → ℤ))ᶜ p with hT
    have hfin : T ≠ ⊤ := by
      intro h
      rw [h, ENat.toNat_top] at hexit
      have : p 0 = 0 := rfl
      exact hz (by rw [← hexit, this]; exact h0)
    refine ⟨i, Nat.lt_succ_self i, T.toNat, ?_, ?_⟩
    · have e : Digraph.hitTime (releaseRun d ∅ (fun _ => -z) ω i)ᶜ ((zd d).walkPath (-z) (ω i)) = T := by
        rw [htr, hwalk, IDLA.Weak.hitTime_compl_translate, releaseRun_empty_eq]
      rw [e]
      exact (ENat.coe_toNat hfin).le
    · simp only [hwalk, hexit, sub_self]
      exact mem_zdCube.2 fun j => by simp
  · -- the sites of the cube are sites of the cluster near `z`
    refine le_trans ?_ hbound
    refine le_trans ?_ hthin.le
    refine Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn (fun w => w + z) ?_ (add_left_injective z).injOn
      ((Finset.finite_toSet _).inter_of_left _))
    rintro w ⟨hw, hwc⟩
    rw [htr, releaseRun_empty_eq] at hw
    refine ⟨hw, ?_⟩
    have h := DivisibleScaling.AbelianBall.zdNorm_sub_le_of_mem_zdCube (Finset.mem_coe.1 hwc)
    rw [sub_zero] at h
    show zdNorm (w + z - z) < rad
    rw [add_sub_cancel_right]
    exact h.trans_lt hrad

end Thin

open Thin

/-- The bound for the event that the first pause is at `z` and the cluster is thin near `z`. The statement about the
first pause, which is a hypothesis here, is not needed: the coupling before the first pause suffices. -/
theorem logThinBound_of (_fp : LogFirstPauseStatement) : LogThinBoundStatement := by
  intro d hd b c C hb hc htent r m hm hmr z hz i
  have hsd : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (show 1 ≤ d by omega)
  have hsd0 : 0 < Real.sqrt d := by linarith
  have hm0 : 0 < m := by linarith
  set k : ℕ := ⌊m / (32 * Real.sqrt d)⌋₊ with hk
  have h2 : 2 ≤ m / (32 * Real.sqrt d) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hk2 : 2 ≤ k := Nat.le_floor (by exact_mod_cast h2)
  have hkle : (k : ℝ) ≤ m / (32 * Real.sqrt d) := Nat.floor_le (by positivity)
  have hkge : m / (64 * Real.sqrt d) ≤ (k : ℝ) := by
    have h1 := Nat.lt_floor_add_one (m / (32 * Real.sqrt d))
    rw [← hk] at h1
    have e : m / (32 * Real.sqrt d) = 2 * (m / (64 * Real.sqrt d)) := by ring
    have h3 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hkm : Real.sqrt d * ((3 * k : ℕ) : ℝ) ≤ 3 * m / 32 := by
    have h := mul_le_mul_of_nonneg_left hkle (show 0 ≤ 3 * Real.sqrt d by positivity)
    have e : 3 * Real.sqrt d * (m / (32 * Real.sqrt d)) = 3 * m / 32 := by
      field_simp
    rw [e] at h
    push_cast
    linarith
  have hkr : (k : ℝ) ≤ r := by
    refine hkle.trans (le_trans ?_ hmr)
    exact div_le_self hm0.le (by linarith)
  -- the cube of radius `3k` about `z` does not contain the source
  have hstart : (fun _ : ℕ => -z) 0 ∉ zdCube d 0 (3 * k) := by
    intro h
    have h' : z ∈ zdCube d 0 (3 * k) := mem_zdCube.2 fun j => by
      have := mem_zdCube.1 h j
      simpa only [Pi.neg_apply, Pi.zero_apply, sub_zero, abs_neg] using this
    have h1 := DivisibleScaling.AbelianBall.zdNorm_sub_le_of_mem_zdCube h'
    rw [sub_zero] at h1
    linarith
  have hsub := Thin.thin_subset (d := d) (D := zdBall d (r + m)) (z := z) (i := i) (k := k) (rad := m / 8)
    (bound := b * (64 * Real.sqrt d) ^ (-(d : ℝ)) * m ^ d) (b := b)
    (show zdNorm (0 : Fin d → ℤ) < r + m by
      have : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]
      linarith)
    (show ¬ zdNorm z < r + m from not_lt.2 hz) (hkm.trans_lt (by linarith))
    (by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_assoc, ← inv_pow, ← mul_pow, inv_mul_eq_div]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkge d) hb.le)
  have key := fun (k' : ℕ) (hk' : 1 ≤ k') (N : ℕ) (x : ℕ → Fin d → ℤ) (hx : ∀ j < N, x j ∉ zdCube d 0 (3 * k')) =>
    htent k' hk' ∅ Set.finite_empty (Set.empty_disjoint _) x N hx
  have hC : 0 ≤ C := by
    have h := key 1 le_rfl 0 (fun _ => 0) (fun j hj => absurd hj (Nat.not_lt_zero j))
    exact nonneg_of_mul_nonneg_left (ENNReal.toReal_nonneg.trans h) (Real.exp_pos _)
  have h := key k (by omega) (i + 1) (fun _ => -z) fun _ _ => hstart
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans (h.trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC
  have hlog : ∀ t : ℝ, 0 ≤ t → 1 ≤ idlaLogFactor d t := by
    intro t ht
    unfold idlaLogFactor
    split_ifs
    · rw [Real.le_log_iff_exp_le (by positivity)]
      linarith
    · exact le_rfl
  have hlk : 1 ≤ idlaLogFactor d k := hlog _ (Nat.cast_nonneg _)
  have hmono : idlaLogFactor d k ≤ idlaLogFactor d r := by
    unfold idlaLogFactor
    split_ifs
    · exact Real.log_le_log (by positivity) (by linarith)
    · exact le_rfl
  refine div_le_div₀ (by positivity) ?_ (by linarith) hmono
  have e : c / (64 * Real.sqrt d) ^ 2 * m ^ 2 = c * (m / (64 * Real.sqrt d)) ^ 2 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkge 2) hc.le

end LaplacianGrowth.IDLALog
