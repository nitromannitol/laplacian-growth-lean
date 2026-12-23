import LaplacianGrowth.Growth.IDLA.Log.Statements
import LaplacianGrowth.Growth.IDLA.Product
import LaplacianGrowth.Growth.IDLA.StackWalkRestart
import LaplacianGrowth.Growth.IDLA.CubeDeathShell
import LaplacianGrowth.Growth.IDLA.Weak
import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Potential.ExitDistribution

/-!
# Internal DLA: the product over the settling sites

For a nonnegative `f` with `f 0 > 0` which is superharmonic on a finite set `D`, the product of `f(Y_i) / f(0)` over
the sites `Y_i` where the particles of internal DLA paused outside `D` settle or pause has mean at most `1`
(`logProduct_holds`). The same holds on the event that a site `y` is vacant, when `f` is superharmonic only on
`D ∖ {y}`. The proof is an induction on the particles, with the earlier walks fixed.
-/

namespace LaplacianGrowth.IDLALog

open MeasureTheory Digraph
open scoped ENNReal

namespace Product

variable {d : ℕ}

/-- A function superharmonic on a finite set `I` has, at the site where the walk from `x` leaves `I`, mean at most
`f x`. -/
theorem integral_exit_le (hd : 1 ≤ d) (I : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ)
    (hI : ∀ x ∈ I, (zd d).laplacian f x ≤ 0) (x : Fin d → ℤ) :
    Integrable (fun u => f (exitSite ↑I ((zd d).walkPath x u))) driverLaw ∧
      ∫ u, f (exitSite ↑I ((zd d).walkPath x u)) ∂driverLaw ≤ f x := by
  constructor
  · set T : Finset (Fin d → ℤ) := insert x (I.biUnion fun y => Finset.univ.image ((zd d).head y)) with hT
    have hmem : ∀ u, exitSite ↑I ((zd d).walkPath x u) ∈ T := by
      intro u
      rcases IDLA.Weak.exitSite_walkPath_eq_or_adj hd (↑I) x u with h | ⟨y, hy, i, hi⟩
      · rw [h]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩⟩)
    have hmeas : Measurable fun u => f (exitSite ↑I ((zd d).walkPath x u)) :=
      (measurable_of_countable f).comp ((measurable_exitSite _).comp ((zd d).measurable_walkPath x))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ z ∈ T, |f z|) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun z => |f z|) (fun z _ => abs_nonneg _) (hmem u)
  by_cases hx : x ∈ I
  swap
  · have hY : ∀ u, exitSite (↑I) ((zd d).walkPath x u) = x := fun u =>
      exitSite_of_notMem (p := (zd d).walkPath x u) (show x ∉ (↑I : Set (Fin d → ℤ)) by simpa using hx)
    simp [hY]
  obtain ⟨hbd, hharm⟩ := BallExit.exitharmonic d hd ↑I I.finite_toSet f (zdExitExp d ↑I f) fun _ => rfl
  have hxI : x ∈ (↑I : Set (Fin d → ℤ)) := hx
  have hge : 0 ≤ f x - zdExitExp d ↑I f x := by
    have hlap : ∀ y ∈ (↑I : Set (Fin d → ℤ)), (zd d).laplacian (fun w => f w - zdExitExp d ↑I f w) y ≤ 0 := by
      intro y hy
      rw [KilledGreen.laplacian_sub_apply, hharm y hy, sub_zero]
      exact hI y hy
    obtain ⟨-, hmin⟩ := zd_discreteMP d hd _ I.finite_toSet ⟨x, hxI⟩ _ hlap
    obtain ⟨w, hw, hle⟩ := hmin x (Or.inl hxI)
    simp only [hbd w hw, sub_self] at hle
    exact hle
  have hY : ∀ u, exitSite (↑I) ((zd d).walkPath x u) =
      (zd d).walkPath x u (Digraph.hitTime ((zd d).outerBoundary ↑I) ((zd d).walkPath x u)).toNat := fun u => by
    rw [ExitDistribution.hitTime_bdry_eq_compl hd (↑I) hxI u]
    rfl
  have hint : ∫ u, f (exitSite ↑I ((zd d).walkPath x u)) ∂driverLaw = zdExitExp d ↑I f x := by
    simp_rw [hY]
    rfl
  rw [hint]
  linarith

/-- A walk from the origin, stopped on leaving a subset of `D`, stops in `D` or on its outer boundary. -/
theorem exit_mem_closure (hd : 1 ≤ d) {D I : Finset (Fin d → ℤ)} (h0 : (0 : Fin d → ℤ) ∈ D) (hI : I ⊆ D)
    (v : ℕ → ℝ) : exitSite ↑I ((zd d).walkPath 0 v) ∈ (D : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary ↑D := by
  rcases IDLA.Weak.exitSite_walkPath_eq_or_adj hd (↑I) 0 v with h | ⟨y, hy, hadj⟩
  · rw [h]
    exact Or.inl h0
  · by_cases hD : exitSite ↑I ((zd d).walkPath 0 v) ∈ (D : Set (Fin d → ℤ))
    · exact Or.inl hD
    · exact Or.inr ⟨hD, y, hI hy, hadj⟩

/-- The induction on the particles, restricted to an event `Q` of the settled set which can only be lost, and on which
`f` is superharmonic on the settled set. -/
theorem lintegral_le_one (hd : 1 ≤ d) (D : Finset (Fin d → ℤ)) (h0 : (0 : Fin d → ℤ) ∈ D)
    (f : (Fin d → ℤ) → ℝ) (hf : ∀ x ∈ (D : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary ↑D, 0 ≤ f x) (hf0 : 0 < f 0)
    (Q : Finset (Fin d → ℤ) → Prop) [DecidablePred Q] (hQ : ∀ I J, I ⊆ J → Q J → Q I)
    (hsup : ∀ I ⊆ D, Q I → ∀ x ∈ I, (zd d).laplacian f x ≤ 0) (j : ℕ) :
    ∫⁻ ω, (if Q (pausedRun d ↑D (fun _ => 0) ω j) then
      ENNReal.ofReal (∏ i ∈ Finset.range j, f (pausedRunExit d ↑D (fun _ => 0) ω i) / f 0) else 0) ∂walksLaw ≤ 1 := by
  have hsubD : ∀ (ω : ℕ → ℕ → ℝ) (i : ℕ), pausedRun d ↑D (fun _ => 0) ω i ⊆ D := fun ω i =>
    Finset.coe_subset.1 (pausedRun_subset _ _ _ _)
  have hfac : ∀ (ω : ℕ → ℕ → ℝ) (i : ℕ), 0 ≤ f (pausedRunExit d ↑D (fun _ => 0) ω i) / f 0 := fun ω i =>
    div_nonneg (hf _ (exit_mem_closure hd h0 (hsubD ω i) (ω i))) hf0.le
  have hmeas : ∀ k, Measurable fun ω : ℕ → ℕ → ℝ => if Q (pausedRun d ↑D (fun _ => 0) ω k) then
      ENNReal.ofReal (∏ i ∈ Finset.range k, f (pausedRunExit d ↑D (fun _ => 0) ω i) / f 0) else 0 := by
    intro k
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurable_pausedRun _ _ k (Set.to_countable {I : Finset (Fin d → ℤ) | Q I}).measurableSet
    · exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
        ((measurable_of_countable f).comp (IDLA.measurable_pausedRunExit _ _ i)).div_const _)
  induction j with
  | zero =>
    refine (lintegral_mono fun ω => ?_).trans (show ∫⁻ _ : ℕ → ℕ → ℝ, (1 : ℝ≥0∞) ∂walksLaw ≤ 1 by simp)
    split_ifs <;> simp
  | succ j ih =>
    rw [IDLA.lintegral_walksLaw_eq_update j (hmeas (j + 1))]
    refine (lintegral_mono fun ω => ?_).trans ih
    have hrun : ∀ u, pausedRun d ↑D (fun _ => 0) (Function.update ω j u) j = pausedRun d ↑D (fun _ => 0) ω j :=
      fun u => IDLA.pausedRun_update_self _ _ ω j u
    have hsub : ∀ u, pausedRun d ↑D (fun _ => 0) ω j ⊆
        pausedRun d ↑D (fun _ => 0) (Function.update ω j u) (j + 1) := fun u => by
      rw [← hrun u]
      exact IDLA.pausedRun_subset_succ _ _ _ j
    have hexit : ∀ u, ∀ i < j, pausedRunExit d ↑D (fun _ => 0) (Function.update ω j u) i =
        pausedRunExit d ↑D (fun _ => 0) ω i := by
      intro u i hi
      have h := IDLA.pausedRun_congr (D : Set (Fin d → ℤ)) (fun _ => 0) i (ω := Function.update ω j u) (ω' := ω)
        fun k hk => Function.update_of_ne (Nat.ne_of_lt (hk.trans hi)) u ω
      unfold pausedRunExit
      rw [h, Function.update_of_ne (Nat.ne_of_lt hi)]
    have hlast : ∀ u, pausedRunExit d ↑D (fun _ => 0) (Function.update ω j u) j =
        exitSite ↑(pausedRun d ↑D (fun _ => 0) ω j) ((zd d).walkPath 0 u) := fun u => by
      unfold pausedRunExit
      rw [hrun u, Function.update_self]
    by_cases hQI : Q (pausedRun d ↑D (fun _ => 0) ω j)
    swap
    · have hz : ∀ u, ¬Q (pausedRun d ↑D (fun _ => 0) (Function.update ω j u) (j + 1)) := fun u h =>
        hQI (hQ _ _ (hsub u) h)
      simp only [if_neg (hz _), lintegral_zero]
      exact zero_le
    rw [if_pos hQI]
    set I := pausedRun d ↑D (fun _ => 0) ω j with hIdef
    set P := ∏ i ∈ Finset.range j, f (pausedRunExit d ↑D (fun _ => 0) ω i) / f 0 with hPdef
    have hP : 0 ≤ P := Finset.prod_nonneg fun i _ => hfac ω i
    obtain ⟨hint, hle⟩ := integral_exit_le hd I f (hsup I (hsubD ω j) hQI) 0
    have hm : Measurable fun u => ENNReal.ofReal (f (exitSite ↑I ((zd d).walkPath 0 u)) / f 0) :=
      ENNReal.measurable_ofReal.comp (((measurable_of_countable f).comp
        ((measurable_exitSite _).comp ((zd d).measurable_walkPath 0))).div_const _)
    have hone : ∫⁻ u, ENNReal.ofReal (f (exitSite ↑I ((zd d).walkPath 0 u)) / f 0) ∂driverLaw ≤ 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const _) (Filter.Eventually.of_forall fun u =>
        div_nonneg (hf _ (exit_mem_closure hd h0 (hsubD ω j) u)) hf0.le), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_div, div_le_one hf0]
      exact hle
    calc _ ≤ ∫⁻ u, ENNReal.ofReal P * ENNReal.ofReal (f (exitSite ↑I ((zd d).walkPath 0 u)) / f 0) ∂driverLaw := by
          refine lintegral_mono fun u => ?_
          split_ifs
          · rw [Finset.prod_range_succ, hlast u,
              Finset.prod_congr rfl fun i hi => by rw [hexit u i (Finset.mem_range.1 hi)], ← hPdef,
              ENNReal.ofReal_mul hP]
          · exact zero_le
      _ = ENNReal.ofReal P * ∫⁻ u, ENNReal.ofReal (f (exitSite ↑I ((zd d).walkPath 0 u)) / f 0) ∂driverLaw :=
          lintegral_const_mul _ hm
      _ ≤ ENNReal.ofReal P * 1 := mul_le_mul_right hone _
      _ = ENNReal.ofReal P := mul_one _

end Product

open Product

/-- The product of `f(Y_i) / f(0)` over the settling sites has mean at most `1` for `f` superharmonic on `D`, and, on
the event that `y` is vacant, for `f` superharmonic on `D ∖ {y}`. -/
theorem logProduct_holds : LogProductStatement := by
  intro d hd D h0 n f hf hf0
  refine ⟨fun hsup => ?_, fun y _ hsup => ?_⟩
  · have h := lintegral_le_one hd D h0 f hf hf0 (fun _ => True) (fun _ _ _ _ => trivial)
      (fun I hI _ x hx => hsup x (hI hx)) n
    simpa using h
  · have h := lintegral_le_one hd D h0 f hf hf0 (fun I => y ∉ I) (fun I J hIJ hJ hI => hJ (hIJ hI))
      (fun I hI hyI x hx => hsup x (hI hx) fun e => hyI (e ▸ hx)) n
    refine le_of_eq_of_le (lintegral_congr fun ω => ?_) h
    by_cases hy : y ∈ pausedRun d ↑D (fun _ => 0) ω n <;> simp [hy]

end LaplacianGrowth.IDLALog
