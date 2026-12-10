import LaplacianGrowth.Potential.ExternalHarmonicMeasure
import LaplacianGrowth.Potential.ExercisesExitTimeChangeWalk
import LaplacianGrowth.Potential.GreenAsymptoticsSymmetry
import LaplacianGrowth.Potential.PotentialKernel
import LaplacianGrowth.Potential.DiagonalPotential

/-!
# The half-plane exit kernel (`x.harmonic.halfplane`, parts (a) and (b))

The solution of `x.harmonic.halfplane` (book pin `65beea4`, `chapter-solutions.tex` lines 2383-2405), parts (a) and (b):

(a) (lines 2384-2395) `v(x, y) = a(x, y + 1) - a(x, y - 1)` for `y ≥ 1` and `v(x, 0) = 1{x = 0}` (`vFun`). Since
`Δa = δ_0` and `a(x, 1) = a(x, -1)`, `v` is discrete harmonic where `y ≥ 1` (`laplacian_vFun`); it is bounded by
`l.potential-kernel` (`vFun_bounded`); `τ < ∞` almost surely (`tau_ne_top_ae`); optional stopping of `v(X_{n ∧ τ})`
gives `p(x, y) = v(x, y)` (`hitExp_vFun`, `exitProb_eq`).

(b) (lines 2397-2404) `a(1, 0) = 1/4`, `a(1, 1) = 1/π` by `l.diagonal-potential`, harmonicity at `(1, 0)` and the
symmetry `a(0, 2) = a(2, 0)` give `p(0, 1) = a(0, 2) = 4 a(1, 0) - 2 a(1, 1) = 1 - 2/π` (`exitProb_zero_one`).
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.ExercisesPlanarHalfplane

local notation "pk" => potentialKernel 2

/-- The horizontal axis `{z ∈ ℤ² : z · 𝐞_2 = 0}`; `τ` is its hitting time. -/
def axis : Set (Fin 2 → ℤ) := {u | u 1 = 0}

/-! ### Symmetries of the potential kernel -/

/-- `a(x, -y) = a(x, y)` (reflection in the horizontal axis, a lattice symmetry). -/
theorem pk_reflect (x y : ℤ) : pk ![x, -y] = pk ![x, y] := by
  have h := GreenAsymptotics.potentialKernel_symm 2 (by norm_num)
    (GreenAsymptotics.isLatticeSymm_symmFun (Equiv.refl (Fin 2)) ![1, -1] (by intro l; fin_cases l <;> simp)) ![x, y]
  convert h using 2
  ext l
  fin_cases l <;> simp [GreenAsymptotics.symmFun]

/-- `a(y, x) = a(x, y)` (exchange of the coordinates, a lattice symmetry). -/
theorem pk_swap (x y : ℤ) : pk ![y, x] = pk ![x, y] := by
  have h := GreenAsymptotics.potentialKernel_symm 2 (by norm_num)
    (GreenAsymptotics.isLatticeSymm_symmFun (Equiv.swap 0 1) ![1, 1] (by intro l; fin_cases l <;> simp)) ![x, y]
  convert h using 2
  ext l
  fin_cases l <;> simp [GreenAsymptotics.symmFun]

/-! ### The function `v` (solution lines 2384-2385) -/

/-- `v(x, y) = a(x, y + 1) - a(x, y - 1)` for `y ≥ 1` and `v(x, 0) = 1{x = 0}` (solution lines 2384-2385). FILL: the
solution defines `v` on `y ≥ 0` only; it is extended by `0` to `y < 0`, a value that never enters. -/
noncomputable def vFun (u : Fin 2 → ℤ) : ℝ :=
  if 1 ≤ u 1 then pk (u + ExercisesFLattice.north) - pk (u - ExercisesFLattice.north) else if u = 0 then 1 else 0

/-- On `y ≥ 0`, `v = a(· + 𝐞_2) - a(· - 𝐞_2) + δ_0`, since `a(x, 1) = a(x, -1)` (solution line 2386). -/
theorem vFun_eq (u : Fin 2 → ℤ) (hu : 0 ≤ u 1) :
    vFun u = pk (u + ExercisesFLattice.north) - pk (u - ExercisesFLattice.north) + if u = 0 then 1 else 0 := by
  unfold vFun
  by_cases h1 : 1 ≤ u 1
  · have hu0 : u ≠ 0 := fun h => by rw [h] at h1; simp at h1
    rw [if_pos h1, if_neg hu0, add_zero]
  · have hu1 : u 1 = 0 := by omega
    rw [if_neg h1]
    have hp : u + ExercisesFLattice.north = ![u 0, 1] := by ext l; fin_cases l <;> simp [ExercisesFLattice.north, hu1]
    have hm : u - ExercisesFLattice.north = ![u 0, -1] := by ext l; fin_cases l <;> simp [ExercisesFLattice.north, hu1]
    rw [hp, hm, pk_reflect, sub_self, zero_add]

theorem laplacian_sub (f g : (Fin 2 → ℤ) → ℝ) (x : Fin 2 → ℤ) :
    (zd 2).laplacian (fun u => f u - g u) x = (zd 2).laplacian f x - (zd 2).laplacian g x := by
  simp only [zd_laplacian_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem laplacian_add (f g : (Fin 2 → ℤ) → ℝ) (x : Fin 2 → ℤ) :
    (zd 2).laplacian (fun u => f u + g u) x = (zd 2).laplacian f x + (zd 2).laplacian g x := by
  simp only [zd_laplacian_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The Laplacian at `x` reads only the values at `x` and its neighbours. -/
theorem laplacian_congr {f g : (Fin 2 → ℤ) → ℝ} {x : Fin 2 → ℤ} (h0 : f x = g x)
    (hp : ∀ i, f (x + Pi.single i 1) = g (x + Pi.single i 1)) (hm : ∀ i, f (x - Pi.single i 1) = g (x - Pi.single i 1)) :
    (zd 2).laplacian f x = (zd 2).laplacian g x := by
  simp only [zd_laplacian_apply, h0, hp, hm]

theorem laplacian_delta (x : Fin 2 → ℤ) (hx : 1 ≤ x 1) :
    (zd 2).laplacian (fun u => if u = 0 then (1 : ℝ) else 0) x = if x = ExercisesFLattice.north then 1 else 0 := by
  rw [zd_laplacian_apply, Fin.sum_univ_two]
  have hx0 : x ≠ 0 := fun h => by rw [h] at hx; simp at hx
  have a1 : x + Pi.single 0 1 ≠ 0 := fun h => by
    have := congrFun h 1; simp at this; omega
  have a2 : x - Pi.single 0 1 ≠ 0 := fun h => by
    have := congrFun h 1; simp at this; omega
  have a3 : x + Pi.single 1 1 ≠ 0 := fun h => by
    have := congrFun h 1; simp at this; omega
  have a4 : x - Pi.single 1 1 = 0 ↔ x = ExercisesFLattice.north := by
    constructor
    · intro h; rw [sub_eq_zero] at h; rw [h]; ext l; fin_cases l <;> simp [ExercisesFLattice.north]
    · intro h; rw [h]; ext l; fin_cases l <;> simp [ExercisesFLattice.north]
  simp only [if_neg hx0, if_neg a1, if_neg a2, if_neg a3]
  by_cases h : x = ExercisesFLattice.north
  · rw [if_pos (a4.2 h), if_pos h]; ring
  · rw [if_neg (fun h' => h (a4.1 h')), if_neg h]; ring

/-- `v` is discrete harmonic where `y ≥ 1` (solution lines 2386-2388): `Δa = δ_0`, and at `(0, 1)` the value `v(0, 0) = 1`
cancels the `-1` from `δ_0`. -/
theorem laplacian_vFun (x : Fin 2 → ℤ) (hx : 1 ≤ x 1) : (zd 2).laplacian vFun x = 0 := by
  have hnb : ∀ i : Fin 2, 0 ≤ (x + Pi.single i (1 : ℤ) : Fin 2 → ℤ) 1 ∧ 0 ≤ (x - Pi.single i (1 : ℤ) : Fin 2 → ℤ) 1 := by
    intro i; fin_cases i <;> simp <;> omega
  have hc : (zd 2).laplacian vFun x = (zd 2).laplacian
      (fun u => (pk (u + ExercisesFLattice.north) - pk (u - ExercisesFLattice.north)) + if u = 0 then (1 : ℝ) else 0) x :=
    laplacian_congr (vFun_eq x (by omega)) (fun i => vFun_eq _ (hnb i).1) (fun i => vFun_eq _ (hnb i).2)
  rw [hc, laplacian_add, laplacian_sub (fun u => pk (u + ExercisesFLattice.north)) (fun u => pk (u - ExercisesFLattice.north)), laplacian_delta x hx]
  have h1 : (zd 2).laplacian (fun u => pk (u + ExercisesFLattice.north)) x = (zd 2).laplacian pk (x + ExercisesFLattice.north) := by
    have := KilledGreen.laplacian_shift pk (-ExercisesFLattice.north) x
    simpa [sub_neg_eq_add] using this
  have h2 : (zd 2).laplacian (fun u => pk (u - ExercisesFLattice.north)) x = (zd 2).laplacian pk (x - ExercisesFLattice.north) :=
    KilledGreen.laplacian_shift pk ExercisesFLattice.north x
  rw [h1, h2, PotentialKernel.laplacian_potentialKernel, PotentialKernel.laplacian_potentialKernel]
  have hp : x + ExercisesFLattice.north ≠ 0 := fun h => by have := congrFun h 1; simp [ExercisesFLattice.north] at this; omega
  have hm : x - ExercisesFLattice.north = 0 ↔ x = ExercisesFLattice.north := sub_eq_zero
  rw [if_neg hp]
  by_cases h : x = ExercisesFLattice.north
  · rw [if_pos (hm.2 h), if_pos h]; ring
  · rw [if_neg (fun h' => h (hm.1 h')), if_neg h]; ring

/-- `v` is bounded, by `l.potential-kernel` (solution line 2388): `|a(z) - (1/2π) log(1 + |z|)| ≤ C`, and
`1 + |z ± 𝐞_2|` differ by a factor at most `3`. -/
theorem vFun_bounded : ∃ C : ℝ, ∀ u, |vFun u| ≤ C := by
  obtain ⟨C, hC⟩ := PotentialKernel.log_bound
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨2 * C + (1 / (2 * Real.pi)) * Real.log 3 + 1, fun u => ?_⟩
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hpi : 0 < 1 / (2 * Real.pi) := by positivity
  unfold vFun
  split_ifs with h1 h2
  · set p := u + ExercisesFLattice.north
    set m := u - ExercisesFLattice.north
    have hpm : p = m + (ExercisesFLattice.north + ExercisesFLattice.north) := by simp only [p, m]; abel
    have hmp : m = p + -(ExercisesFLattice.north + ExercisesFLattice.north) := by simp only [p, m]; abel
    have hee : ExercisesFLattice.north + ExercisesFLattice.north = ![0, 2] := by ext l; fin_cases l <;> simp [ExercisesFLattice.north]
    have hee' : -(ExercisesFLattice.north + ExercisesFLattice.north) = ![0, -2] := by rw [hee]; ext l; fin_cases l <;> simp
    have h2n : zdNorm (ExercisesFLattice.north + ExercisesFLattice.north) = 2 := by
      rw [hee]; simp [zdNorm, Fin.sum_univ_two]
    have h2n' : zdNorm (-(ExercisesFLattice.north + ExercisesFLattice.north)) = 2 := by
      rw [hee']; simp [zdNorm, Fin.sum_univ_two]
    have hnp : zdNorm p ≤ zdNorm m + 2 := by rw [hpm, ← h2n]; exact KilledGreen.zdNorm_add_le _ _
    have hnm : zdNorm m ≤ zdNorm p + 2 := by rw [hmp, ← h2n']; exact KilledGreen.zdNorm_add_le _ _
    have hp0 : 0 ≤ zdNorm p := Real.sqrt_nonneg _
    have hm0 : 0 ≤ zdNorm m := Real.sqrt_nonneg _
    have hl1 : Real.log (1 + zdNorm p) - Real.log (1 + zdNorm m) ≤ Real.log 3 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith)
    have hl2 : Real.log (1 + zdNorm m) - Real.log (1 + zdNorm p) ≤ Real.log 3 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith)
    have e1 := hC p
    have e2' := hC m
    rw [abs_le] at e1 e2' ⊢
    constructor <;> nlinarith
  · rw [abs_one]; linarith [mul_nonneg hpi.le hlog3]
  · rw [abs_zero]; linarith [mul_nonneg hpi.le hlog3]

/-! ### Optional stopping (solution lines 2388-2395) -/

theorem head_coord_ge (u : Fin 2 → ℤ) (i : Fin ((zd 2).deg u)) : u 1 - 1 ≤ (zd 2).head u i 1 := by
  simp only [zd]
  split_ifs with h
  · simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  · simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs <;> omega

/-- Before `τ` the walk from `z` with `z · 𝐞_2 ≥ 1` stays where `y ≥ 1` (it moves by one step at a time). -/
theorem walk_upper (z : Fin 2 → ℤ) (hz : 1 ≤ z 1) (ω : ℕ → ℝ) :
    ∀ k : ℕ, (k : ℕ∞) < Digraph.hitTime axis ((zd 2).walkPath z ω) → 1 ≤ (zd 2).walkPath z ω k 1 := by
  intro k
  induction k with
  | zero => intro _; simpa [Digraph.walkPath] using hz
  | succ k ih =>
    intro hk
    have hk' : (k : ℕ∞) < Digraph.hitTime axis ((zd 2).walkPath z ω) :=
      lt_of_le_of_lt (by exact_mod_cast Nat.le_succ k) hk
    have h1 := ih hk'
    have hne : (zd 2).walkPath z ω (k + 1) ∉ axis := fun hmem =>
      absurd (Digraph.hitT_le_of_mem axis _ (k + 1) hmem) (not_le.2 hk)
    have h2 := head_coord_ge ((zd 2).walkPath z ω k) (BallExit.idx (d := 2) (by norm_num) (ω k))
    rw [← BallExit.walkPath_succ_zd (d := 2) (by norm_num)] at h2
    simp only [axis, Set.mem_setOf_eq] at hne
    omega

/-- `τ < ∞` almost surely, "by Lemma `l.polya` in dimension one" (solution line 2389). Observed at the times when it
changes, the vertical coordinate is simple random walk on `ℤ`: `TimeChange.proj_walkPath` with `d = 2`, `m = 1` (the
vertical coordinate of `X_n` is `Y_{N n}`, `N n` the number of changes before `n`), and `TimeChange.map_PhiSeq` (the
instructions of `Y` have the law of the walk). By `l.polya` with `d = 1` (`Polya.recurrent_of_le_two`, through
`Polya.ae_infinite_visits_zd`) it visits `0`, and at that time the walk is on the axis. -/
theorem tau_ne_top_ae (z : Fin 2 → ℤ) :
    ∀ᵐ ω ∂driverLaw, Digraph.hitTime axis ((zd 2).walkPath z ω) ≠ ⊤ := by
  have hm : (1 : ℕ) < 2 := by norm_num
  have hY : ∀ᵐ ω ∂driverLaw,
      {j : ℕ | (zd (2 - 1)).walkPath (TimeChange.proj hm z) (TimeChange.PhiSeq 2 1 ω) j = 0}.Infinite :=
    ae_of_ae_map TimeChange.measurable_PhiSeq.aemeasurable (by
      rw [TimeChange.map_PhiSeq hm]
      exact Polya.ae_infinite_visits_zd (d := 2 - 1) (by norm_num) (by norm_num) (TimeChange.proj hm z) 0)
  filter_upwards [hY, TimeChange.ae_nice hm] with ω hY hω
  obtain ⟨j, hj⟩ := hY.nonempty
  have hj' : (zd (2 - 1)).walkPath (TimeChange.proj hm z) (TimeChange.PhiSeq 2 1 ω) j = 0 := hj
  obtain ⟨n0, hn0⟩ := TimeChange.N_unbounded hω j
  obtain ⟨n, -, hn⟩ := TimeChange.exists_eq_of_le (TimeChange.N 2 1 ω) (TimeChange.N_zero ω)
    (TimeChange.N_succ_le ω) n0 j hn0
  have hproj := TimeChange.proj_walkPath hm (by norm_num) (by norm_num) n ω hω z
  rw [hn, hj'] at hproj
  have hmem : (zd 2).walkPath z ω n ∈ axis := by
    have h0 := congrFun hproj ⟨0, by norm_num⟩
    simpa [TimeChange.proj, axis] using h0
  intro htop
  have h : Digraph.hitTime axis ((zd 2).walkPath z ω) ≤ (n : ℕ∞) := Digraph.hitT_le_of_mem axis _ n hmem
  rw [htop] at h
  exact ENat.coe_ne_top n (top_le_iff.1 h)

/-- Optional stopping of `v(X_{n ∧ τ})` (solution lines 2388-2391): `E_z[v(X_τ)] = v(z)` for `z · 𝐞_2 ≥ 1`. The process
`v(X_{n ∧ τ})` is the stopped martingale `v(X_n) - (2d)⁻¹ ∑_{k<n} Δv(X_k)` (its compensator vanishes before `τ`, where
`y ≥ 1`), bounded, so `t.DOST` (a) applies. -/
theorem hitExp_vFun (z : Fin 2 → ℤ) (hz : 1 ≤ z 1) : zdHitExp 2 axis vFun z = vFun z := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  obtain ⟨C, hC⟩ := vFun_bounded
  have hM := KilledGreen.martingale_Mg (d := 2) (by norm_num) vFun hC z
  have hT := BallExit.isStoppingTime_hitTime (d := 2) z axis
  have hfin := tau_ne_top_ae z
  have hMg : ∀ ω (m : ℕ), (m : ℕ∞) ≤ Digraph.hitTime axis ((zd 2).walkPath z ω) →
      KilledGreen.Mg vFun z m ω = vFun ((zd 2).walkPath z ω m) := by
    intro ω m hm
    unfold KilledGreen.Mg
    have : ∑ k ∈ Finset.range m, (zd 2).laplacian vFun ((zd 2).walkPath z ω k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => laplacian_vFun _ (walk_upper z hz ω k ?_)
      exact lt_of_lt_of_le (by exact_mod_cast Finset.mem_range.1 hk) hm
    rw [this]
    ring
  have hbd : ∀ n, ∀ᵐ ω ∂driverLaw,
      |stoppedProcess (KilledGreen.Mg vFun z) (fun ω => Digraph.hitTime axis ((zd 2).walkPath z ω)) n ω| ≤ C := by
    intro n
    refine ae_of_all _ fun ω => ?_
    rw [BallExit.stoppedProcess_eq_toNat]
    have hne : min (n : ℕ∞) (Digraph.hitTime axis ((zd 2).walkPath z ω)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.coe_ne_top n) (min_le_left _ _)
    rw [hMg ω _ ((ENat.coe_toNat hne).le.trans (min_le_right _ _))]
    exact hC _
  obtain ⟨-, hval⟩ := martingale_optionalStopping driverLaw BallExit.driverFiltration (KilledGreen.Mg vFun z) _ hM hT
    hfin (Or.inl ⟨fun _ => C, integrable_const C, hbd⟩)
  have h0 : ∀ ω, KilledGreen.Mg vFun z 0 ω = vFun z := fun ω => by simp [KilledGreen.Mg, Digraph.walkPath]
  have hsv : ∀ ω, Digraph.hitTime axis ((zd 2).walkPath z ω) ≠ ⊤ →
      stoppedValue (KilledGreen.Mg vFun z) (fun ω => Digraph.hitTime axis ((zd 2).walkPath z ω)) ω =
        vFun ((zd 2).walkPath z ω (Digraph.hitTime axis ((zd 2).walkPath z ω)).toNat) := by
    intro ω h
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h
    have e : stoppedValue (KilledGreen.Mg vFun z) (fun ω => Digraph.hitTime axis ((zd 2).walkPath z ω)) ω =
        KilledGreen.Mg vFun z k ω := by
      show KilledGreen.Mg vFun z (Digraph.hitTime axis ((zd 2).walkPath z ω)).untopA ω = _
      rw [← hk]
      rfl
    rw [e, hMg ω k hk.le, ← hk, ENat.toNat_coe]
  have h1 : zdHitExp 2 axis vFun z = ∫ ω, stoppedValue (KilledGreen.Mg vFun z)
      (fun ω => Digraph.hitTime axis ((zd 2).walkPath z ω)) ω ∂driverLaw := by
    unfold zdHitExp
    exact integral_congr_ae (hfin.mono fun ω hω => (hsv ω hω).symm)
  rw [h1, hval]
  simp [h0]

/-- The event `{τ < ∞, X_τ · 𝐞_1 = 0}` of the statement. -/
def exitEvent (z : Fin 2 → ℤ) : Set (ℕ → ℝ) :=
  {ω | Digraph.hitTime axis ((zd 2).walkPath z ω) ≠ ⊤ ∧
    (zd 2).walkPath z ω (Digraph.hitTime axis ((zd 2).walkPath z ω)).toNat 0 = 0}

/-- On `{τ < ∞}` the walk is on the axis at time `τ`, so `X_τ · 𝐞_1 = 0` means `X_τ = 0`. -/
theorem exitEvent_eq (z : Fin 2 → ℤ) : exitEvent z = ExternalHarmonicMeasure.hitEvent axis z 0 := by
  ext ω
  simp only [exitEvent, ExternalHarmonicMeasure.hitEvent, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h, h0⟩
    refine ⟨h, ?_⟩
    have hmem := ExternalHarmonicMeasure.walk_hit_mem (K := axis) z ω h
    simp only [axis, Set.mem_setOf_eq] at hmem
    ext l
    fin_cases l
    · exact h0
    · exact hmem
  · rintro ⟨h, h0⟩
    exact ⟨h, by rw [h0]; rfl⟩

theorem measurableSet_exitEvent (z : Fin 2 → ℤ) : MeasurableSet (exitEvent z) := by
  rw [exitEvent_eq]
  exact ExternalHarmonicMeasure.measurableSet_hitEvent axis z 0

/-- (a) (solution line 2393): `p(x, y) = a(x, y + 1) - a(x, y - 1)` for `y ≥ 1`: on `{τ < ∞}`, `v(X_τ) = 1{X_τ · 𝐞_1 = 0}`
(`X_τ` lies on the axis), so `p(z) = E_z[v(X_τ)] = v(z)`. -/
theorem exitProb_eq (z : Fin 2 → ℤ) (hz : 0 < z 1) :
    (driverLaw (exitEvent z)).toReal = pk (z + ExercisesFLattice.north) - pk (z - ExercisesFLattice.north) := by
  have hz1 : 1 ≤ z 1 := hz
  have h := hitExp_vFun z hz1
  rw [vFun, if_pos hz1] at h
  rw [← h]
  unfold zdHitExp
  rw [← measureReal_def, ← integral_indicator_one (measurableSet_exitEvent z)]
  refine integral_congr_ae ((tau_ne_top_ae z).mono fun ω hω => ?_)
  have hmem := ExternalHarmonicMeasure.walk_hit_mem (K := axis) z ω hω
  set X := (zd 2).walkPath z ω (Digraph.hitTime axis ((zd 2).walkPath z ω)).toNat with hX
  simp only [axis, Set.mem_setOf_eq] at hmem
  have hv : vFun X = if X = 0 then 1 else 0 := by
    rw [vFun_eq X (by omega), show X - ExercisesFLattice.north = ![X 0, -1] by ext l; fin_cases l <;> simp [ExercisesFLattice.north, hmem],
      show X + ExercisesFLattice.north = ![X 0, 1] by ext l; fin_cases l <;> simp [ExercisesFLattice.north, hmem], pk_reflect, sub_self, zero_add]
  have hX0 : X = 0 ↔ X 0 = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; ext l; fin_cases l <;> simp [h, hmem]
  show _ = vFun X
  rw [hv]
  by_cases h0 : X 0 = 0
  · rw [if_pos (hX0.2 h0), Set.indicator_of_mem (show ω ∈ exitEvent z from ⟨hω, h0⟩)]; rfl
  · rw [if_neg (fun h => h0 (hX0.1 h)), Set.indicator_of_notMem (show ω ∉ exitEvent z from fun h => h0 h.2)]

/-! ### Part (b) (solution lines 2397-2404) -/

/-- `a(1, 1) = 1/π`, from `l.diagonal-potential` at `n = 0`. -/
theorem pk_one_one : pk ![1, 1] = 1 / Real.pi := by
  have h := ((DiagonalPotential.diagonal_potential).2 0).1
  simp only [Nat.cast_zero, zero_add, mul_zero] at h
  have h0 : pk ![(0 : ℤ), 0] = 0 := by
    rw [show (![(0 : ℤ), 0] : Fin 2 → ℤ) = 0 by ext l; fin_cases l <;> rfl]; exact PotentialKernel.potentialKernel_zero
  rw [h0, sub_zero] at h
  simpa using h

/-- (b) (solution lines 2397-2404): `p(0, 1) = a(0, 2) = 4 a(1, 0) - 2 a(1, 1) = 1 - 2/π`, by `Δa(1, 0) = 0`, `a(1, 0) = 1/4`,
`a(1, 1) = 1/π`, `a(1, -1) = a(1, 1)` and `a(0, 2) = a(2, 0)`. -/
theorem exitProb_zero_one : (driverLaw (exitEvent ![0, 1])).toReal = 1 - 2 / Real.pi := by
  rw [exitProb_eq _ (by simp)]
  have hp : (![0, 1] : Fin 2 → ℤ) + ExercisesFLattice.north = ![0, 2] := by ext l; fin_cases l <;> simp [ExercisesFLattice.north]
  have hm : (![0, 1] : Fin 2 → ℤ) - ExercisesFLattice.north = 0 := by ext l; fin_cases l <;> simp [ExercisesFLattice.north]
  rw [hp, hm, PotentialKernel.potentialKernel_zero, sub_zero, pk_swap]
  -- harmonicity of `a` at `(1, 0)`
  have hlap := PotentialKernel.laplacian_potentialKernel ![1, 0]
  rw [if_neg (by intro h; have := congrFun h 0; simp at this), zd_laplacian_apply, Fin.sum_univ_two] at hlap
  have q1 : (![1, 0] : Fin 2 → ℤ) + Pi.single 0 1 = ![2, 0] := by ext l; fin_cases l <;> simp
  have q2 : (![1, 0] : Fin 2 → ℤ) - Pi.single 0 1 = 0 := by ext l; fin_cases l <;> simp
  have q3 : (![1, 0] : Fin 2 → ℤ) + Pi.single 1 1 = ![1, 1] := by ext l; fin_cases l <;> simp
  have q4 : (![1, 0] : Fin 2 → ℤ) - Pi.single 1 1 = ![1, -1] := by ext l; fin_cases l <;> simp
  rw [q1, q2, q3, q4, PotentialKernel.potentialKernel_zero, pk_reflect, pk_one_one,
    PotentialKernel.potentialKernel_basis] at hlap
  have h2pi : (2 : ℝ) / Real.pi = 1 / Real.pi + 1 / Real.pi := by ring
  linarith

end LaplacianGrowth.ExercisesPlanarHalfplane
