import LaplacianGrowth.Growth.IDLA.Log.Statements
import LaplacianGrowth.Growth.DivisibleScaling.DivSandCirc
import LaplacianGrowth.Growth.DivisibleScaling.ExercisesSupport
import LaplacianGrowth.Divisible.HarmonicMass
import LaplacianGrowth.Divisible.Thorough
import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Potential.ExitDistribution

/-!
# Internal DLA: a walk rarely leaves a sparsely occupied shell

Let `S` be the shell of width `h` of the cube of half-width `L`, let `O ⊆ S` have at most `ω_d h^d / 4^(d+2)` sites, and
let `y` lie on the middle level of `S`. The walk from `y` leaves `S` before it reaches `S ∖ O` with probability at most
`1/16` (`logShell_holds`).

The probability `ψ(x)` of this event for the walk from `x` is subharmonic on `S`. The divisible sandpile started from
mass `ω_d (h/4)^d` at `y` stays inside `S`, so the average of `ψ` against its final configuration bounds `ψ(y)`, and
that average is at most the number of sites of `O`.
-/

namespace LaplacianGrowth.IDLALog

open MeasureTheory Digraph

namespace Shell

variable {d : ℕ}

/-- The probability that the walk from `x` leaves `A` outside `S`. -/
private noncomputable def psi (A S : Set (Fin d → ℤ)) (x : Fin d → ℤ) : ℝ :=
  driverLaw.real {ω | exitSite A ((zd d).walkPath x ω) ∉ S}

theorem psi_nonneg (A S : Set (Fin d → ℤ)) (x : Fin d → ℤ) : 0 ≤ psi A S x := measureReal_nonneg

theorem psi_le_one (A S : Set (Fin d → ℤ)) (x : Fin d → ℤ) : psi A S x ≤ 1 := measureReal_le_one

theorem psi_of_notMem {A S : Set (Fin d → ℤ)} {x : Fin d → ℤ} (hxA : x ∉ A) (hxS : x ∈ S) :
    psi A S x = 0 := by
  have h : {ω : ℕ → ℝ | exitSite A ((zd d).walkPath x ω) ∉ S} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => hω ?_
    rw [exitSite_of_notMem (p := (zd d).walkPath x ω) (show x ∉ A from hxA)]
    exact hxS
  rw [psi, h, measureReal_empty]

/-- On `A ∪ ∂A` the probability is the exit expectation of the indicator of the complement of `S`. -/
theorem psi_eq_zdExitExp (hd : 1 ≤ d) (A S : Set (Fin d → ℤ)) {x : Fin d → ℤ}
    (hx : x ∈ A ∨ x ∈ (zd d).outerBoundary A) : psi A S x = zdExitExp d A (Sᶜ.indicator 1) x := by
  have hY : ∀ ω, exitSite A ((zd d).walkPath x ω) =
      (zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat := by
    intro ω
    by_cases hxA : x ∈ A
    · rw [ExitDistribution.hitTime_bdry_eq_compl hd A hxA ω]
      rfl
    · have hxB : x ∈ (zd d).outerBoundary A := hx.resolve_left hxA
      rw [Digraph.hitTime_of_mem _ ((zd d).walkPath x ω) hxB,
        exitSite_of_notMem (p := (zd d).walkPath x ω) (show x ∉ A from hxA)]
      rfl
  have hmeas : MeasurableSet {ω : ℕ → ℝ | exitSite A ((zd d).walkPath x ω) ∉ S} :=
    ((measurable_exitSite A).comp ((zd d).measurable_walkPath x)) (Set.to_countable Sᶜ).measurableSet
  unfold psi zdExitExp
  rw [← integral_indicator_one hmeas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  show _ = Sᶜ.indicator 1 ((zd d).walkPath x ω _)
  rw [← hY ω]
  rfl

/-- `ψ` is subharmonic on `S`: it is harmonic on `O`, and it vanishes on `S ∖ O`. -/
theorem laplacian_psi_nonneg (hd : 1 ≤ d) (O : Finset (Fin d → ℤ)) (S : Set (Fin d → ℤ)) {x : Fin d → ℤ}
    (hxS : x ∈ S) : 0 ≤ (zd d).laplacian (psi ↑O S) x := by
  by_cases hxO : x ∈ (↑O : Set (Fin d → ℤ))
  · obtain ⟨-, hharm⟩ := BallExit.exitharmonic d hd ↑O O.finite_toSet (Sᶜ.indicator 1)
      (zdExitExp d ↑O (Sᶜ.indicator 1)) fun _ => rfl
    have heq : (zd d).laplacian (psi ↑O S) x = (zd d).laplacian (zdExitExp d ↑O (Sᶜ.indicator 1)) x := by
      unfold Digraph.laplacian
      refine Finset.sum_congr rfl fun i _ => ?_
      have hhead : (zd d).head x i ∈ (↑O : Set (Fin d → ℤ)) ∨
          (zd d).head x i ∈ (zd d).outerBoundary ↑O := by
        by_cases h : (zd d).head x i ∈ (↑O : Set (Fin d → ℤ))
        · exact Or.inl h
        · exact Or.inr ⟨h, x, hxO, ⟨i, rfl⟩⟩
      rw [psi_eq_zdExitExp hd _ _ hhead, psi_eq_zdExitExp hd _ _ (Or.inl hxO)]
    rw [heq, hharm x hxO]
  · unfold Digraph.laplacian
    refine Finset.sum_nonneg fun i _ => ?_
    rw [psi_of_notMem hxO hxS, sub_zero]
    exact psi_nonneg _ _ _

/-- The divisible sandpile started from mass `m` at `y`: odometer, final configuration and the support bound. -/
theorem exists_sandpile (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ m : ℝ, 0 < m → ∀ y : Fin d → ℤ,
    ∃ u σ : (Fin d → ℤ) → ℝ, (∀ x, 0 ≤ u x) ∧ (∀ x, σ x ≤ 1) ∧
      (∀ x, σ x = (Pi.single y m : (Fin d → ℤ) → ℝ) x + (zd d).laplacian u x) ∧
      ∀ x, u x ≠ 0 → x - y ∈ zdBall d (pointSourceRadius d m + c) := by
  have hd1 : 1 ≤ d := le_trans one_le_two hd
  obtain ⟨c, hc, _, H⟩ := DivisibleScaling.divsandcirc hd
  obtain ⟨v, hv⟩ := Digraph.exists_isThorough (V := Fin d → ℤ)
  refine ⟨c, hc, fun m hm y => ?_⟩
  obtain ⟨hfin, ⟨-, hfull, hball⟩, -⟩ := H m hm v hv
  refine ⟨fun x => ((zd d).divOdometerLim (Pi.single y m) v x).toReal, (zd d).divFinal (Pi.single y m) v,
    fun _ => ENNReal.toReal_nonneg, fun x => ?_, fun _ => rfl, fun x hx => ?_⟩
  · rw [DivisibleScaling.divFinal_single hd1 y m hv hv x]
    exact (hfin (x - y)).2.2
  · dsimp only at hx
    rw [DivisibleScaling.toReal_divOdometerLim_single hd1 y m hv hv x] at hx
    exact hball (hfull (pos_iff_ne_zero.2 (ENNReal.toReal_ne_zero.1 hx).1))

/-- A site within distance less than `h/2`, in every coordinate, of a site of the middle level lies in the shell. -/
theorem mem_logShell_of_near {L : ℤ} {h : ℕ} {x y : Fin d → ℤ} (hy : ∀ i, |y i| ≤ L - (h / 2 : ℕ))
    (hy' : ∃ i, |y i| = L - (h / 2 : ℕ)) (hxy : ∀ i, 2 * |x i - y i| < (h : ℤ)) : x ∈ logShell d L h := by
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := abs_sub_abs_le_abs_sub (x i) (y i)
    have h2 := hy i
    have h3 := hxy i
    omega
  · obtain ⟨i, hi⟩ := hy'
    refine ⟨i, ?_⟩
    have h1 := abs_sub_abs_le_abs_sub (y i) (x i)
    rw [abs_sub_comm (y i)] at h1
    have h3 := hxy i
    omega

/-- The average against the final configuration: if `σ = m δ_y + Δu ≤ 1`, `ψ` is subharmonic where `u` lives and
vanishes on `S ∖ O`, then `m ψ(y)` is at most the number of sites of `O`. -/
theorem average_le (O : Finset (Fin d → ℤ)) {S : Set (Fin d → ℤ)} (hSfin : S.Finite)
    {u σ ψ : (Fin d → ℤ) → ℝ} {m : ℝ} {y : Fin d → ℤ} (hu0 : ∀ x, 0 ≤ u x) (hσ1 : ∀ x, σ x ≤ 1)
    (hσ : ∀ x, σ x = (Pi.single y m : (Fin d → ℤ) → ℝ) x + (zd d).laplacian u x) (huS : ∀ x, u x ≠ 0 → x ∈ S)
    (hlapS : ∀ x, (zd d).laplacian u x ≠ 0 → x ∈ S) (hσS : ∀ x, σ x ≠ 0 → x ∈ S) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψ1 : ∀ x, ψ x ≤ 1) (hψsub : ∀ x ∈ S, 0 ≤ (zd d).laplacian ψ x) (hψ : ∀ x ∈ S, x ∉ O → ψ x = 0) :
    m * ψ y ≤ O.card := by
  classical
  have hufin : (Function.support u).Finite := hSfin.subset fun x hx => huS x hx
  have hlow : m * ψ y ≤ ∑ᶠ x, σ x * ψ x := by
    have hsplit : (fun x => σ x * ψ x) = fun x =>
        (Pi.single y m : (Fin d → ℤ) → ℝ) x * ψ x + (zd d).laplacian u x * ψ x :=
      funext fun x => by rw [hσ, add_mul]
    have hf1 : (Function.support fun x => (Pi.single y m : (Fin d → ℤ) → ℝ) x * ψ x).Finite := by
      refine (Set.finite_singleton y).subset fun x hx => by_contra fun hxy => hx ?_
      show (Pi.single y m : (Fin d → ℤ) → ℝ) x * ψ x = 0
      rw [Pi.single_eq_of_ne (show x ≠ y from hxy), zero_mul]
    have hf2 : (Function.support fun x => (zd d).laplacian u x * ψ x).Finite :=
      hSfin.subset fun x hx => hlapS x (left_ne_zero_of_mul hx)
    have e1 : ∑ᶠ x, (Pi.single y m : (Fin d → ℤ) → ℝ) x * ψ x = m * ψ y := by
      rw [finsum_eq_single _ y, Pi.single_eq_same]
      intro x hx
      rw [Pi.single_eq_of_ne hx, zero_mul]
    have e2 : 0 ≤ ∑ᶠ x, u x * (zd d).laplacian ψ x := by
      refine finsum_nonneg fun x => ?_
      by_cases hx : u x = 0
      · rw [hx, zero_mul]
      · exact mul_nonneg (hu0 x) (hψsub x (huS x hx))
    rw [hsplit, finsum_add_distrib hf1 hf2,
      (zd d).finsum_laplacian_mul_eq (zd_isSimple d) (zd_isSymmetric d) u ψ hufin, e1]
    exact le_add_of_nonneg_right e2
  refine hlow.trans ?_
  have hsupp : (Function.support fun x => σ x * ψ x) ⊆ ↑hSfin.toFinset := fun x hx =>
    hSfin.mem_toFinset.2 (hσS x (left_ne_zero_of_mul hx))
  have hterm : ∀ x ∈ hSfin.toFinset, σ x * ψ x ≤ if x ∈ O then (1 : ℝ) else 0 := by
    intro x hx
    split_ifs with hxO
    · have h1 : σ x * ψ x ≤ 1 * ψ x := mul_le_mul_of_nonneg_right (hσ1 x) (hψ0 x)
      rw [one_mul] at h1
      exact h1.trans (hψ1 x)
    · rw [hψ x (hSfin.mem_toFinset.1 hx) hxO, mul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_boole]
  exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2

end Shell

open Shell

/-- A walk from the middle level of a sparsely occupied shell leaves the shell before it reaches a vacant site of the
shell with probability at most `1/16`. -/
theorem logShell_holds : LogShellStatement := by
  intro d hd
  have hd1 : 1 ≤ d := le_trans one_le_two hd
  obtain ⟨c, hc, hsp⟩ := exists_sandpile hd
  refine ⟨⌈4 * c + 4⌉₊, Nat.one_le_ceil_iff.2 (by positivity), ?_⟩
  intro L h hh O _ hcard y hy1 hy2
  have hh4 : 4 * c + 4 ≤ (h : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hh)
  have hh0 : (0 : ℝ) < h := by linarith
  have hω : 0 < unitBallVolume d := GreenContinuum.unitBallVolume_pos d
  set m : ℝ := unitBallVolume d * ((h : ℝ) / 4) ^ d with hmdef
  have hm : 0 < m := mul_pos hω (pow_pos (by positivity) d)
  have hrad : pointSourceRadius d m = h / 4 := by
    unfold pointSourceRadius
    rw [hmdef, mul_div_cancel_left₀ _ hω.ne', one_div,
      Real.pow_rpow_inv_natCast (by positivity) (by omega)]
  obtain ⟨u, σ, hu0, hσ1, hσ, husupp⟩ := hsp m hm y
  set S := logShell d L h with hS
  have hnear : ∀ x : Fin d → ℤ, (∀ i, 2 * |x i - y i| < (h : ℤ)) → x ∈ S := fun x hx =>
    mem_logShell_of_near hy1 hy2 hx
  -- the odometer lives within distance `h/4 + c` of `y`
  have hucoord : ∀ x, u x ≠ 0 → ∀ i, ((|x i - y i| : ℤ) : ℝ) < h / 4 + c := by
    intro x hx i
    have h1 := ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm (x - y) i
    have h2 : zdNorm (x - y) < pointSourceRadius d m + c := husupp x hx
    rw [hrad] at h2
    rw [Int.cast_abs]
    exact h1.trans_lt h2
  have huS : ∀ x, u x ≠ 0 → x ∈ S := by
    intro x hx
    refine hnear x fun i => ?_
    have h1 := hucoord x hx i
    have h2 : ((2 * |x i - y i| : ℤ) : ℝ) < ((h : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      linarith
    exact_mod_cast h2
  have hnbr : ∀ x i, u ((zd d).head x i) ≠ 0 → x ∈ S := by
    intro x i hx
    refine hnear x fun j => ?_
    have h1 := hucoord _ hx j
    have hadj : (zd d).Adj x ((zd d).head x i) := ⟨i, rfl⟩
    rw [zd_adj_iff] at hadj
    have h2 : |x j - (zd d).head x i j| ≤ 1 := hadj ▸
      Finset.single_le_sum (f := fun k => |x k - (zd d).head x i k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : |x j - y j| ≤ |(zd d).head x i j - y j| + 1 := by
      have := abs_sub_le (x j) ((zd d).head x i j) (y j)
      omega
    have h4 : ((|x j - y j| : ℤ) : ℝ) ≤ ((|(zd d).head x i j - y j| : ℤ) : ℝ) + 1 := by exact_mod_cast h3
    have h5 : ((2 * |x j - y j| : ℤ) : ℝ) < ((h : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      linarith
    exact_mod_cast h5
  have hSfin : S.Finite :=
    (Set.Finite.pi' fun _ : Fin d => Set.finite_Icc (-L) L).subset fun x hx i => abs_le.1 (hx.1 i)
  have hyS : y ∈ S := hnear y fun i => by
    rw [sub_self, abs_zero, mul_zero]
    exact_mod_cast hh0
  have hlapS : ∀ x, (zd d).laplacian u x ≠ 0 → x ∈ S := by
    intro x hx
    by_contra hxS
    have hux : u x = 0 := by_contra fun h => hxS (huS x h)
    refine hx (Finset.sum_eq_zero fun i _ => ?_)
    rw [hux, sub_zero]
    exact by_contra fun h => hxS (hnbr x i h)
  have hσS : ∀ x, σ x ≠ 0 → x ∈ S := by
    intro x hx
    by_contra hxS
    have hxy : x ≠ y := fun e => hxS (e ▸ hyS)
    refine hx ?_
    rw [hσ, Pi.single_eq_of_ne hxy, zero_add]
    exact by_contra fun h => hxS (hlapS x h)
  -- the average of `ψ` against the final configuration
  have havg : m * psi (↑O) S y ≤ O.card :=
    average_le O hSfin hu0 hσ1 hσ huS hlapS hσS (psi_nonneg _ _) (psi_le_one _ _)
      (fun x hx => laplacian_psi_nonneg hd1 O S hx)
      fun x hx hxO => psi_of_notMem (show x ∉ (↑O : Set (Fin d → ℤ)) from hxO) hx
  have hfinal : m * psi (↑O) S y ≤ m * (1 / 16) := by
    have he : unitBallVolume d / 4 ^ (d + 2) * (h : ℝ) ^ d = m * (1 / 16) := by
      rw [hmdef, div_pow, pow_add]
      ring
    exact havg.trans (hcard.trans he.le)
  exact le_of_mul_le_mul_left hfinal hm

end LaplacianGrowth.IDLALog
