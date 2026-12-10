import LaplacianGrowth.Stack.Basic
import LaplacianGrowth.Walk.HitTime
import LaplacianGrowth.Potential.GreenZd
import LaplacianGrowth.Growth.DivisibleScaling.Defs

/-!
# Internal DLA in `ℤ^d`, single source: definitions (`chapter-idla-single-source.tex`, book pin `65beea4`)

The objects of the chapter that the library does not have yet. Line numbers are lines of
`chapter-idla-single-source.tex` at `65beea4`.

* `exitSite A p`, the site where the path `p` first leaves `A` (the endpoint of a walk "stopped on exiting `A`", line 9);
* `releaseRun d O s ω`, particles released one at a time onto the occupied set `O`, each walking until it first reaches
  an unoccupied site (lines 613-618, `l.cubedeath`; with `O = ∅`, lines 3-5);
* `idlaCluster d s ω n`, the IDLA cluster `A_n` (lines 3-11; `A_0 = ∅`, line 10), particle `i` starting at `s i`;
* `walksLaw`, independent walk drivers, one sequence per particle ("independent simple random walks", lines 77, 223, 310,
  616); `idlaLaw d s n`, the law of `A_n`;
* `stackLaw d` and `iidStacks`, independent uniform stacks of instructions (lines 74-78, 129-132);
* `pausedRun d B s ω N`, the set `I_N` of the paused process (lines 222-225, 309-312), with `pausedRunExit` (the site
  `Y_i`, lines 250-251) and `pauseTime`; `restartRun d B s ω N`, the occupied set after the paused particles are
  restarted in order, each continuing its own walk (lines 342-344);
* `IsIDLACoupling μ A law`, random finite sets on one probability space with prescribed marginal laws
  (`chapter-multiple-sources.tex`; the coupling form of `c.idla-hausdorff`, lines 822-836);
* `idlaLogFactor d r`, the factor `ℓ(r)` (`eq:idla-log-factor`, lines 293-299).

The walk is the library's `walkPath` on the lattice digraph `zd d`, driven by `driverLaw`; hitting times are
`Digraph.hitTime` (`ℕ∞`, `⊤` when the set is never hit). Particles are numbered from `0` (the book numbers them from `1`).

Junk values. `exitSite A p` is `p 0` when `p` never leaves `A`; then `p 0 ∈ A`, so adding `exitSite A p` to `A` adds no
site (`exitSite_mem_of_hitTime_eq_top`): this is the book's convention that "a particle that never reaches an
unoccupied site adds no occupied site" (lines 617-618), and for a finite occupied set it happens with probability zero
(lines 129-130).
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth

variable {d : ℕ}

/-! ### Exit sites and sequential release -/

/-- The site where the path `p` first leaves `A`: `p` at the hitting time of `Aᶜ` (the endpoint of a walk "stopped on
exiting `A`", line 9). If `p` never leaves `A`, the value is the junk value `p 0`, a site of `A`. -/
noncomputable def exitSite (A : Set (Fin d → ℤ)) (p : ℕ → Fin d → ℤ) : Fin d → ℤ :=
  p (Digraph.hitTime Aᶜ p).toNat

/-- Particles released one at a time onto the occupied set `O` (lines 613-618): particle `i` starts at `s i`, walks with
the drivers `ω i` until it first reaches an unoccupied site, and settles there. `releaseRun d O s ω i` is the occupied
set after the first `i` particles. A particle that never reaches an unoccupied site adds no occupied site (lines
617-618; `releaseRun_succ_of_hitTime_eq_top`). -/
noncomputable def releaseRun (d : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) :
    ℕ → Set (Fin d → ℤ)
  | 0 => O
  | i + 1 => insert (exitSite (releaseRun d O s ω i) ((zd d).walkPath (s i) (ω i))) (releaseRun d O s ω i)

/-- The IDLA cluster `A_n` (lines 3-11): `A_0 = ∅`, and `A_{n+1}` is `A_n` with the endpoint of the walk of particle
`n` (book: particle `n + 1`), started at `s n` with drivers `ω n` and stopped on exiting `A_n`. The book's single source
is `s = fun _ => 0`; the starting sites `s` serve the multiple-source chapter. A `Finset`, so that the cluster is a
random variable with values in a countable space (`measurable_idlaCluster`). -/
noncomputable def idlaCluster (d : ℕ) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) : ℕ → Finset (Fin d → ℤ)
  | 0 => ∅
  | n + 1 => insert (exitSite (idlaCluster d s ω n : Set (Fin d → ℤ)) ((zd d).walkPath (s n) (ω n))) (idlaCluster d s ω n)

/-- Independent walk drivers, one driver sequence `ω i` per particle `i` ("independent simple random walks", lines 77,
223, 310, 616): the product of copies of `driverLaw`. -/
noncomputable def walksLaw : Measure (ℕ → ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => driverLaw

/-- The law of the IDLA cluster `A_n` with starting sites `s` (lines 3-11). -/
noncomputable def idlaLaw (d : ℕ) (s : ℕ → Fin d → ℤ) (n : ℕ) : Measure (Finset (Fin d → ℤ)) :=
  walksLaw.map fun ω => idlaCluster d s ω n

/-! ### Independent uniform stacks of instructions -/

/-- Independent uniform stacks (lines 74-78, 129-132): one driver sequence `u x` per site `x`, independent across sites. -/
noncomputable def stackLaw (d : ℕ) : Measure ((Fin d → ℤ) → ℕ → ℝ) := Measure.infinitePi fun _ : Fin d → ℤ => driverLaw

/-- The stacks of instructions read off the drivers `u` (lines 74-78): the arrow `ρ_{j+1}(x)` is the out-edge that the
instruction `u x j` selects, as for one step of the walk (`zd_head_iidStacks`). Under `stackLaw d` the arrows are
independent and uniform. Needs `d ≥ 1` (a site of `ℤ^d` has `2d` out-edges). -/
noncomputable def iidStacks (hd : 1 ≤ d) (u : (Fin d → ℤ) → ℕ → ℝ) : Stack.Stacks (zd d) :=
  fun x j => (zd d).stepIndex x (show 0 < 2 * d by omega) (u x j)

/-! ### The paused process and the restart (lines 220-226, 309-312, 341-349) -/

open Classical in
/-- The paused process (lines 222-225, 309-312): particles `0, 1, …` are released in order, particle `i` starting at
`s i` with drivers `ω i`. A particle settles at the first unoccupied site of `B` it reaches, and is paused if it leaves
`B` first. `pausedRun d B s ω i` is the set `I_i` of sites where the first `i` particles settle. The particle stops at
`Y_i`, "the first site outside `I_{i-1}` visited by particle `i`, where it settles or is paused" (lines 250-251):
the exit site of its walk from the settled set; it settles if `Y_i ∈ B` and is paused otherwise. -/
noncomputable def pausedRun (d : ℕ) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) :
    ℕ → Finset (Fin d → ℤ)
  | 0 => ∅
  | i + 1 =>
    if exitSite (pausedRun d B s ω i : Set (Fin d → ℤ)) ((zd d).walkPath (s i) (ω i)) ∈ B then
      insert (exitSite (pausedRun d B s ω i : Set (Fin d → ℤ)) ((zd d).walkPath (s i) (ω i))) (pausedRun d B s ω i)
    else pausedRun d B s ω i

/-- The site `Y_i` where particle `i` of the paused process settles or is paused (lines 250-251): the first site outside
the settled set `I_i` that its walk visits. -/
noncomputable def pausedRunExit (d : ℕ) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (i : ℕ) :
    Fin d → ℤ :=
  exitSite (pausedRun d B s ω i : Set (Fin d → ℤ)) ((zd d).walkPath (s i) (ω i))

/-- The time at which particle `i` of the paused process settles or is paused: the hitting time of the complement of
the settled set `I_i` by its walk (`0` if it is never hit, a junk value of probability zero). -/
noncomputable def pauseTime (d : ℕ) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (i : ℕ) : ℕ :=
  (Digraph.hitTime (pausedRun d B s ω i : Set (Fin d → ℤ))ᶜ ((zd d).walkPath (s i) (ω i))).toNat

open Classical in
/-- The restart (lines 341-344): after the `N` particles of the paused process, the paused particles are restarted in
order, "each continuing its own walk until it first reaches an unoccupied site". `restartCluster d B s ω N k` is the
occupied set after the paused particles among `0, …, k - 1` have been restarted; it starts from `I_N`. Particle `k` is
paused when `Y_k ∉ B`; it continues its walk `ω k` from its pause time. -/
noncomputable def restartCluster (d : ℕ) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (N : ℕ) :
    ℕ → Finset (Fin d → ℤ)
  | 0 => pausedRun d B s ω N
  | k + 1 =>
    if pausedRunExit d B s ω k ∉ B then
      insert (exitSite (restartCluster d B s ω N k : Set (Fin d → ℤ))
          fun t => (zd d).walkPath (s k) (ω k) (pauseTime d B s ω k + t))
        (restartCluster d B s ω N k)
    else restartCluster d B s ω N k

/-- The occupied set after all the paused particles of the paused process of `N` particles are restarted in order
(lines 341-344). With `B = 𝔹_{r-2}` and every start at `0`, the book identifies its law with that of `A_N` (lines
343-349: "every move uses fresh randomness", the stack/walk equivalence, a library theorem to come); the inclusion
`I_N ⊂ restartRun` is `pausedRun_subset_restartRun`. -/
noncomputable def restartRun (d : ℕ) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (N : ℕ) :
    Finset (Fin d → ℤ) :=
  restartCluster d B s ω N N

/-! ### Couplings and the factor `ℓ(r)` -/

/-- A coupling of random finite sets `A n` with marginal laws `law n`: random variables on one probability space, `A n`
with law `law n`, nothing being assumed about their joint law ("under every coupling", `chapter-multiple-sources.tex`;
the coupling form of `c.idla-hausdorff`). For IDLA, `law = idlaLaw d s`. -/
def IsIDLACoupling {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Ω → Finset (Fin d → ℤ))
    (law : ℕ → Measure (Finset (Fin d → ℤ))) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ n, Measurable (A n) ∧ μ.map (A n) = law n

/-- The factor `ℓ(r)` (`eq:idla-log-factor`, lines 293-299): `log(e + r)` for `d = 2` and `1` for `d ≥ 3` (the value `1`
for `d ≤ 1` is not used: the chapter has `d ≥ 2`, line 25). -/
noncomputable def idlaLogFactor (d : ℕ) (r : ℝ) : ℝ := if d = 2 then Real.log (Real.exp 1 + r) else 1

/-! ### Sanity lemmas -/

section Sanity

/-- Sanity (`exitSite`): a path starting outside `A` leaves `A` at time `0`. -/
theorem exitSite_of_notMem {A : Set (Fin d → ℤ)} {p : ℕ → Fin d → ℤ} (h : p 0 ∉ A) : exitSite A p = p 0 := by
  have h0 : Digraph.hitTime Aᶜ p = 0 := Digraph.hitTime_of_mem Aᶜ p h
  simp [exitSite, h0]

/-- Sanity (`exitSite`): if the path leaves `A`, its exit site is outside `A`. -/
theorem exitSite_notMem {A : Set (Fin d → ℤ)} {p : ℕ → Fin d → ℤ} (h : Digraph.hitTime Aᶜ p ≠ ⊤) :
    exitSite A p ∉ A := by
  obtain ⟨j, hj, hjH⟩ := Digraph.hitT_attain Aᶜ p h
  simpa [exitSite, hjH] using hj

/-- Sanity (`exitSite`, the junk value): if the path never leaves `A`, its exit site is `p 0`, a site of `A`. -/
theorem exitSite_mem_of_hitTime_eq_top {A : Set (Fin d → ℤ)} {p : ℕ → Fin d → ℤ} (h : Digraph.hitTime Aᶜ p = ⊤) :
    exitSite A p ∈ A := by
  have h0 : p 0 ∈ A := by
    by_contra h0
    rw [Digraph.hitTime_of_mem Aᶜ p h0] at h
    exact ENat.zero_ne_top h
  simpa [exitSite, h] using h0

/-- Sanity (`exitSite`): before its exit time the path stays in `A`. -/
theorem mem_of_lt_hitTime {A : Set (Fin d → ℤ)} {p : ℕ → Fin d → ℤ} {t : ℕ} (ht : (t : ℕ∞) < Digraph.hitTime Aᶜ p) :
    p t ∈ A := by
  by_contra h
  exact absurd (Digraph.hitT_le_of_mem Aᶜ p t h) (not_le.2 ht)

/-- Sanity (`releaseRun`): the occupied set only grows. -/
theorem releaseRun_subset_succ (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (i : ℕ) :
    releaseRun d O s ω i ⊆ releaseRun d O s ω (i + 1) :=
  Set.subset_insert _ _

/-- Sanity (`releaseRun`, lines 617-618): a particle that never reaches an unoccupied site adds no occupied site. -/
theorem releaseRun_succ_of_hitTime_eq_top (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (i : ℕ)
    (h : Digraph.hitTime (releaseRun d O s ω i)ᶜ ((zd d).walkPath (s i) (ω i)) = ⊤) :
    releaseRun d O s ω (i + 1) = releaseRun d O s ω i :=
  Set.insert_eq_of_mem (exitSite_mem_of_hitTime_eq_top h)

/-- Sanity (`idlaCluster`): `A_1 = {s 0}`, the first particle settles where it starts (`A_0 = ∅`, line 10). -/
theorem idlaCluster_one (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) : idlaCluster d s ω 1 = {s 0} := by
  have h : exitSite (∅ : Set (Fin d → ℤ)) ((zd d).walkPath (s 0) (ω 0)) = s 0 :=
    (exitSite_of_notMem (Set.notMem_empty _)).trans rfl
  simp only [idlaCluster, Finset.coe_empty, h]
  rfl

/-- Sanity (`idlaCluster`): the clusters grow, `A_n ⊂ A_{n+1}` (lines 7-8). -/
theorem idlaCluster_subset_succ (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (n : ℕ) :
    idlaCluster d s ω n ⊆ idlaCluster d s ω (n + 1) :=
  Finset.subset_insert _ _

/-- Sanity (`idlaCluster`): `A_n` has at most `n` sites (exactly `n` when every walk leaves the cluster, line 5). -/
theorem card_idlaCluster_le (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (n : ℕ) : (idlaCluster d s ω n).card ≤ n := by
  induction n with
  | zero => simp [idlaCluster]
  | succ n ih =>
    simp only [idlaCluster]
    exact (Finset.card_insert_le _ _).trans (by omega)

theorem measurable_exitSite (A : Set (Fin d → ℤ)) : Measurable (exitSite A) := by
  have he : Measurable fun q : (ℕ → Fin d → ℤ) × ℕ => q.1 q.2 :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  have h : Measurable fun p : ℕ → Fin d → ℤ => (Digraph.hitTime Aᶜ p).toNat :=
    (measurable_of_countable ENat.toNat).comp (Digraph.measurable_hitTime _)
  exact he.comp (measurable_id.prodMk h)

/-- Sanity (`idlaCluster`): the cluster `A_n` is a random variable, a measurable function of the drivers with values in
the countable space of finite sets. -/
theorem measurable_idlaCluster (s : ℕ → Fin d → ℤ) (n : ℕ) : Measurable fun ω : ℕ → ℕ → ℝ => idlaCluster d s ω n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hF : ∀ F : Finset (Fin d → ℤ), Measurable fun ω : ℕ → ℕ → ℝ =>
        insert (exitSite (F : Set (Fin d → ℤ)) ((zd d).walkPath (s n) (ω n))) F := fun F =>
      (measurable_of_countable fun v => insert v F).comp
        ((measurable_exitSite _).comp ((Digraph.measurable_walkPath (zd d) (s n)).comp (measurable_pi_apply n)))
    exact (measurable_from_prod_countable_left (f := fun q : (ℕ → ℕ → ℝ) × Finset (Fin d → ℤ) =>
        insert (exitSite (q.2 : Set (Fin d → ℤ)) ((zd d).walkPath (s n) (q.1 n))) q.2) hF).comp
      (measurable_id.prodMk ih)

/-- Sanity (`walksLaw`): a probability measure. -/
instance isProbabilityMeasure_walksLaw : IsProbabilityMeasure walksLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  unfold walksLaw
  infer_instance

/-- Sanity (`idlaLaw`): the law of `A_n` is a probability measure on finite sets. -/
instance isProbabilityMeasure_idlaLaw (s : ℕ → Fin d → ℤ) (n : ℕ) : IsProbabilityMeasure (idlaLaw d s n) :=
  Measure.isProbabilityMeasure_map (measurable_idlaCluster s n).aemeasurable

/-- Sanity (`stackLaw`): a probability measure. -/
instance isProbabilityMeasure_stackLaw : IsProbabilityMeasure (stackLaw d) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  unfold stackLaw
  infer_instance

/-- Sanity (`iidStacks`): the arrow `ρ_{j+1}(x)` leads where one step of the walk from `x` with the instruction `u x j`
leads (lines 74-78: the stack picture indexes the instructions by location). -/
theorem zd_head_iidStacks (hd : 1 ≤ d) (u : (Fin d → ℤ) → ℕ → ℝ) (x : Fin d → ℤ) (j : ℕ) :
    (zd d).head x (iidStacks hd u x j) = (zd d).stepTo x (u x j) := by
  unfold Digraph.stepTo
  rw [dif_pos (show 0 < (zd d).deg x from show 0 < 2 * d by omega)]
  rfl

open Classical in
/-- Sanity (`pausedRun`): one step of the paused process: particle `i` settles at `Y_i` if `Y_i ∈ B`, and is paused
otherwise (lines 224-225). -/
theorem pausedRun_succ (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (i : ℕ) :
    (pausedRun d B s ω (i + 1) : Set (Fin d → ℤ)) =
      if pausedRunExit d B s ω i ∈ B then insert (pausedRunExit d B s ω i) (pausedRun d B s ω i : Set (Fin d → ℤ))
      else (pausedRun d B s ω i : Set (Fin d → ℤ)) := by
  simp only [pausedRun, pausedRunExit]
  split_ifs <;> simp

/-- Sanity (`pausedRun`): particles settle only in `B`, `I_N ⊂ B` (line 273). -/
theorem pausedRun_subset (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (i : ℕ) :
    (pausedRun d B s ω i : Set (Fin d → ℤ)) ⊆ B := by
  induction i with
  | zero => simp [pausedRun]
  | succ i ih =>
    rw [pausedRun_succ]
    split_ifs with h
    · exact Set.insert_subset h ih
    · exact ih

/-- Sanity (`pausedRun`): the set `I_N` is a random variable. -/
theorem measurable_pausedRun (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (i : ℕ) :
    Measurable fun ω : ℕ → ℕ → ℝ => pausedRun d B s ω i := by
  classical
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    let g : Finset (Fin d → ℤ) → (Fin d → ℤ) → Finset (Fin d → ℤ) := fun F v => if v ∈ B then insert v F else F
    have hF : ∀ F : Finset (Fin d → ℤ), Measurable fun ω : ℕ → ℕ → ℝ =>
        g F (exitSite (F : Set (Fin d → ℤ)) ((zd d).walkPath (s i) (ω i))) := fun F =>
      (measurable_of_countable (g F)).comp
        ((measurable_exitSite _).comp ((Digraph.measurable_walkPath (zd d) (s i)).comp (measurable_pi_apply i)))
    have hm := (measurable_from_prod_countable_left (f := fun q : (ℕ → ℕ → ℝ) × Finset (Fin d → ℤ) =>
        g q.2 (exitSite (q.2 : Set (Fin d → ℤ)) ((zd d).walkPath (s i) (q.1 i)))) hF).comp
      (measurable_id.prodMk ih)
    have heq : (fun ω : ℕ → ℕ → ℝ => pausedRun d B s ω (i + 1)) =
        ((fun q : (ℕ → ℕ → ℝ) × Finset (Fin d → ℤ) =>
          g q.2 (exitSite (q.2 : Set (Fin d → ℤ)) ((zd d).walkPath (s i) (q.1 i)))) ∘
          fun ω => (id ω, pausedRun d B s ω i)) := by
      funext ω
      rfl
    rw [heq]
    exact hm

/-- Sanity (`pausedRunExit`, `pauseTime`): at its pause time the walk of particle `i` is at `Y_i`, and before it the walk
stays in the settled set `I_i` (lines 250-251: `Y_i` is the first site outside `I_i` it visits). -/
theorem walkPath_pauseTime (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (i : ℕ) :
    (zd d).walkPath (s i) (ω i) (pauseTime d B s ω i) = pausedRunExit d B s ω i ∧
      ∀ t < pauseTime d B s ω i,
        Digraph.hitTime (pausedRun d B s ω i : Set (Fin d → ℤ))ᶜ ((zd d).walkPath (s i) (ω i)) ≠ ⊤ →
        (zd d).walkPath (s i) (ω i) t ∈ pausedRun d B s ω i := by
  refine ⟨rfl, fun t ht hT => ?_⟩
  refine Finset.mem_coe.1 (mem_of_lt_hitTime ?_)
  obtain ⟨j, -, hjH⟩ := Digraph.hitT_attain _ _ hT
  unfold pauseTime at ht
  rw [hjH] at ht ⊢
  simp only [ENat.toNat_coe] at ht
  exact_mod_cast ht

/-- Sanity (`restartCluster`): restarting adds sites and removes none. -/
theorem restartCluster_subset_succ (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (N k : ℕ) :
    restartCluster d B s ω N k ⊆ restartCluster d B s ω N (k + 1) := by
  by_cases h : pausedRunExit d B s ω k ∈ B
  · simp [restartCluster, h]
  · simp [restartCluster, h, Finset.subset_insert]

/-- Sanity (`restartRun`, the easy half of the coupling of lines 341-349): `I_N` is contained in the occupied set after
the restart, `I_N ⊂ restartRun`. -/
theorem pausedRun_subset_restartRun (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (N : ℕ) :
    pausedRun d B s ω N ⊆ restartRun d B s ω N := by
  have h : ∀ k, pausedRun d B s ω N ⊆ restartCluster d B s ω N k := by
    intro k
    induction k with
    | zero => exact subset_rfl
    | succ k ih => exact ih.trans (restartCluster_subset_succ B s ω N k)
  exact h N

/-- Sanity (`IsIDLACoupling`): the clusters built from one family of independent walks form a coupling (the canonical
growing process of lines 7-8), so the hypothesis "for every coupling" can be met. -/
theorem isIDLACoupling_idlaCluster (s : ℕ → Fin d → ℤ) :
    IsIDLACoupling walksLaw (fun n ω => idlaCluster d s ω n) (idlaLaw d s) :=
  ⟨inferInstance, fun n => ⟨measurable_idlaCluster s n, rfl⟩⟩

/-- Sanity (`idlaLogFactor`): `ℓ(r) ≥ 1` for `r ≥ 0`. -/
theorem one_le_idlaLogFactor (d : ℕ) {r : ℝ} (hr : 0 ≤ r) : 1 ≤ idlaLogFactor d r := by
  unfold idlaLogFactor
  split_ifs
  · rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  · exact le_rfl

/-- Sanity (`idlaLogFactor`): `ℓ(r) ≤ log(e + r)` for `r ≥ 0` (used at line 859). -/
theorem idlaLogFactor_le_log (d : ℕ) {r : ℝ} (hr : 0 ≤ r) : idlaLogFactor d r ≤ Real.log (Real.exp 1 + r) := by
  have h1 : 1 ≤ Real.log (Real.exp 1 + r) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  unfold idlaLogFactor
  split_ifs
  · exact le_rfl
  · exact h1

end Sanity

/-! ### Satisfiability witnesses for the hypotheses of the chapter's statements -/

section Witnesses

/-- Witness: the radius `r = (n/ω_d)^{1/d}` of `n` particles, `pointSourceRadius d n` of the divisible-sandpile chapter,
exceeds every given bound for some positive integer `n` (the hypotheses `r > η` of `l.idla-fn-quadratic`, line 183, and
`r ≥ 4`, `2 ≤ ρ ≤ r/2` of `t.IDLAinner`, lines 308 and 314, can be met). -/
theorem exists_nat_le_idla_radius (hd : 1 ≤ d) (R : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ R ≤ pointSourceRadius d n := by
  have hω : 0 < unitBallVolume d := GreenContinuum.unitBallVolume_pos d
  obtain ⟨n, hn⟩ := exists_nat_ge (max R 0 ^ d * unitBallVolume d)
  refine ⟨n + 1, by omega, ?_⟩
  have h1 : max R 0 ^ d ≤ ((n + 1 : ℕ) : ℝ) / unitBallVolume d := by
    rw [le_div_iff₀ hω]
    push_cast
    linarith
  unfold pointSourceRadius
  calc R ≤ max R 0 := le_max_left _ _
    _ = (max R 0 ^ d) ^ (1 / (d : ℝ)) := by
      rw [one_div, Real.pow_rpow_inv_natCast (le_max_right _ _) (by omega)]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by positivity)

/-- Witness (`l.abelianproperty`, `c.abelianproperty`, lines 84-117): with no particles, the empty sequence is a complete
sequence of legal moves (for every stacks `ρ`). -/
theorem isLegalSeq_isCompleteSeq_nil_zero (ρ : Stack.Stacks (zd d)) :
    Stack.IsLegalSeq ρ (Stack.StackState.init 0) [] ∧ Stack.IsCompleteSeq ρ (Stack.StackState.init 0) [] :=
  ⟨trivial, fun _ => by simp [Stack.StackState.init]⟩

/-- Witness (`l.idla-product`, lines 226-227): for every finite `B` and `z`, a positive `L ≥ 𝒢_B(z, z)` and a
`λ ∈ (0, 1/(2L)]` exist. -/
theorem exists_idla_product_constants (B : Finset (Fin d → ℤ)) (z : Fin d → ℤ) :
    ∃ L lam : ℝ, 0 < L ∧ (zdKilledGreen d ↑B z z).toReal ≤ L ∧ 0 < lam ∧ lam ≤ 1 / (2 * L) := by
  have h0 : 0 ≤ (zdKilledGreen d ↑B z z).toReal := ENNReal.toReal_nonneg
  exact ⟨(zdKilledGreen d ↑B z z).toReal + 1, 1 / (2 * ((zdKilledGreen d ↑B z z).toReal + 1)), by linarith,
    by linarith, by positivity, le_rfl⟩

/-- Witness (`l.thetrenches`, `l.cubedeath`, lines 545-546, 613-615): for `d ≥ 1` there are sites outside every cube
`𝒬(0, R) = zdCube d 0 R`. -/
theorem exists_notMem_cube (hd : 1 ≤ d) (R : ℕ) : ∃ x : Fin d → ℤ, x ∉ zdCube d 0 R := by
  refine ⟨fun _ => (R : ℤ) + 1, fun h => ?_⟩
  have := mem_zdCube.1 h ⟨0, hd⟩
  rw [Pi.zero_apply, sub_zero, abs_of_pos (by positivity)] at this
  linarith

end Witnesses

end LaplacianGrowth
