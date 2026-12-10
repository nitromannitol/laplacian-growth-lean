import LaplacianGrowth.Growth.IDLA.Defs
import LaplacianGrowth.Potential.BallExit

/-! # Arrows, release rules and their laws, the paused process and its restart

Part of `LaplacianGrowth.Growth.IDLA.StackWalk` (split along its sections; the main results are in that module). -/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA

variable {d : ℕ}

/-! ### Arrows -/

/-- The arrow selected by the instruction `v`: the out-edge index `⌊2d v⌋` (clamped) of a site of `ℤ^d`, as for one step
of the walk (`Digraph.stepIndex`; on `ℤ^d` it does not depend on the site). -/
noncomputable def arrowOf (hd : 1 ≤ d) (v : ℝ) : Fin (2 * d) :=
  (zd d).stepIndex 0 (show 0 < 2 * d by omega) v

/-- The arrow `0`, the junk value of a step that reads nothing. -/
def arrow0 (hd : 1 ≤ d) : Fin (2 * d) := ⟨0, by omega⟩

theorem measurable_arrowOf (hd : 1 ≤ d) : Measurable (arrowOf hd) :=
  (zd d).walk1_measurable_stepIndex 0 (show 0 < 2 * d by omega)

/-- Each arrow is selected with probability `1/(2d)`. -/
theorem stepLaw_arrowOf (hd : 1 ≤ d) (e : Fin (2 * d)) :
    stepLaw {v | arrowOf hd v = e} = ((2 * d : ℕ) : ℝ≥0∞)⁻¹ :=
  (zd d).stepLaw_stepIndex_eq 0 (show 0 < 2 * d by omega) e

/-- One step of the walk from `x` with the instruction `v` follows the arrow `arrowOf hd v`. -/
theorem stepTo_eq_head_arrowOf (hd : 1 ≤ d) (x : Fin d → ℤ) (v : ℝ) :
    (zd d).stepTo x v = (zd d).head x (arrowOf hd v) := by
  unfold Digraph.stepTo
  rw [dif_pos (show 0 < (zd d).deg x from show 0 < 2 * d by omega)]
  rfl

/-! ### Release rules run on arrows and on streams of instructions -/

section Reader

variable {S K : Type*} (hd : 1 ≤ d) (s₀ : S) (rds : S → Bool) (step : S → Fin (2 * d) → S) (key : S → K)

/-- The run of a release rule (initial state `s₀`, transition `step`) on the arrows `a`: the state after `n` steps. A
step that reads nothing ignores its arrow. -/
def runQ (a : ℕ → Fin (2 * d)) : ℕ → S
  | 0 => s₀
  | n + 1 => step (runQ a n) (a n)

/-- The keys of the streams read before step `n` along the arrows `a`, in order (`rds s` says whether the state `s`
reads). -/
def keysQ (a : ℕ → Fin (2 * d)) : ℕ → List K
  | 0 => []
  | n + 1 => if rds (runQ s₀ step a n) then keysQ a n ++ [key (runQ s₀ step a n)] else keysQ a n

/-- The state after `n` steps depends only on the first `n` arrows. -/
theorem runQ_congr {a a' : ℕ → Fin (2 * d)} {n : ℕ} (h : ∀ j < n, a j = a' j) :
    runQ s₀ step a n = runQ s₀ step a' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runQ]
    rw [ih fun j hj => h j (by omega), h n (by omega)]

theorem keysQ_congr {a a' : ℕ → Fin (2 * d)} {n : ℕ} (h : ∀ j < n, a j = a' j) :
    keysQ s₀ rds step key a n = keysQ s₀ rds step key a' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [keysQ]
    rw [ih fun j hj => h j (by omega), runQ_congr s₀ step fun j hj => h j (by omega)]

/-- The keys read up to step `i` are a prefix of those read up to step `j ≥ i`. -/
theorem keysQ_prefix (a : ℕ → Fin (2 * d)) {i j : ℕ} (hij : i ≤ j) :
    keysQ s₀ rds step key a i <+: keysQ s₀ rds step key a j := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih =>
    simp only [keysQ]
    split_ifs
    · exact ih.trans (List.prefix_append _ _)
    · exact ih

variable [DecidableEq K]

/-- The arrow read in the state `p.1`, the keys `p.2` having been read before: the next unused instruction of the stream
with key `key p.1`, its index being the number of earlier reads of that stream. -/
noncomputable def readArrow (p : S × List K) (w : K → ℕ → ℝ) : Fin (2 * d) :=
  if rds p.1 then arrowOf hd (w (key p.1) (p.2.count (key p.1))) else arrow0 hd

/-- The run of the release rule on the streams `w`: the state and the keys read, after `n` steps. -/
noncomputable def runW (w : K → ℕ → ℝ) : ℕ → S × List K
  | 0 => (s₀, [])
  | n + 1 =>
    (step (runW w n).1 (readArrow hd rds key (runW w n) w),
      if rds (runW w n).1 then (runW w n).2 ++ [key (runW w n).1] else (runW w n).2)

/-- The arrows read by the release rule on the streams `w`. -/
noncomputable def arrowsW (w : K → ℕ → ℝ) (n : ℕ) : Fin (2 * d) :=
  readArrow hd rds key (runW hd s₀ rds step key w n) w

/-- The run on the streams is the run on the arrows it reads. -/
theorem runW_eq (w : K → ℕ → ℝ) (n : ℕ) :
    runW hd s₀ rds step key w n =
      (runQ s₀ step (arrowsW hd s₀ rds step key w) n, keysQ s₀ rds step key (arrowsW hd s₀ rds step key w) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runW, runQ, keysQ, arrowsW]
    rw [ih]

/-- The instruction read at step `j` along the arrows `b`: the stream `key` of the state, at the index given by the
number of earlier reads of that stream. -/
def coordQ (b : ℕ → Fin (2 * d)) (j : ℕ) : K × ℕ :=
  (key (runQ s₀ step b j), (keysQ s₀ rds step key b j).count (key (runQ s₀ step b j)))

/-- Every instruction is read at most once: two reading steps read different instructions. -/
theorem coordQ_injOn (b : ℕ → Fin (2 * d)) :
    Set.InjOn (coordQ s₀ rds step key b) {j | rds (runQ s₀ step b j) = true} := by
  have key_lt : ∀ i j, i < j → rds (runQ s₀ step b i) = true →
      coordQ s₀ rds step key b i ≠ coordQ s₀ rds step key b j := by
    intro i j hij hi h
    simp only [coordQ, Prod.mk.injEq] at h
    obtain ⟨hk, hc⟩ := h
    have h1 : keysQ s₀ rds step key b (i + 1) =
        keysQ s₀ rds step key b i ++ [key (runQ s₀ step b i)] := by
      simp [keysQ, hi]
    have hpre := (keysQ_prefix s₀ rds step key b (show i + 1 ≤ j by omega)).sublist.count_le
      (key (runQ s₀ step b i))
    rw [h1, List.count_append, List.count_singleton_self] at hpre
    rw [hk] at hpre hc
    omega
  intro i hi j hj h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (key_lt i j hij hi)
  · exact hij
  · exact absurd h.symm (key_lt j i hij hj)

/-- If the first `j` arrows read on `w` are those of `b`, the run on `w` after `j` steps is the run on `b`. -/
theorem runW_of_agree (w : K → ℕ → ℝ) (b : ℕ → Fin (2 * d)) {j : ℕ}
    (h : ∀ i < j, arrowsW hd s₀ rds step key w i = b i) :
    runW hd s₀ rds step key w j = (runQ s₀ step b j, keysQ s₀ rds step key b j) := by
  rw [runW_eq, runQ_congr s₀ step h, keysQ_congr s₀ rds step key h]

/-- The first `n` arrows read on `w` are those of `b` if and only if, for every step `j < n`, the instruction read along
`b` selects `b j` (and `b j` is the junk arrow at a step that reads nothing). -/
theorem arrowsW_prefix_iff (w : K → ℕ → ℝ) (b : ℕ → Fin (2 * d)) (n : ℕ) :
    (∀ j < n, arrowsW hd s₀ rds step key w j = b j) ↔
      ∀ j < n, readArrow hd rds key (runQ s₀ step b j, keysQ s₀ rds step key b j) w = b j := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro h j hj
      have hb : ∀ i < j, arrowsW hd s₀ rds step key w i = b i := fun i hi => h i (by omega)
      rw [← runW_of_agree hd s₀ rds step key w b hb]
      exact h j hj
    · intro h j hj
      have hb : ∀ i < j, arrowsW hd s₀ rds step key w i = b i :=
        fun i hi => (ih.2 fun i' hi' => h i' (by omega)) i (by omega)
      show readArrow hd rds key (runW hd s₀ rds step key w j) w = b j
      rw [runW_of_agree hd s₀ rds step key w b hb]
      exact h j hj

/-- The factor of the cylinder formula for step `j` along `b`: `1/(2d)` at a reading step; at a step that reads nothing,
`1` if `b j` is the junk arrow and `0` otherwise. -/
noncomputable def cylFactor (b : ℕ → Fin (2 * d)) (j : ℕ) : ℝ≥0∞ :=
  if rds (runQ s₀ step b j) then ((2 * d : ℕ) : ℝ≥0∞)⁻¹ else if b j = arrow0 hd then 1 else 0

theorem measurableSet_arrowsW_prefix (b : ℕ → Fin (2 * d)) (n : ℕ) :
    MeasurableSet {w : K → ℕ → ℝ | ∀ j < n, arrowsW hd s₀ rds step key w j = b j} := by
  have he : {w : K → ℕ → ℝ | ∀ j < n, arrowsW hd s₀ rds step key w j = b j} =
      ⋂ j ∈ Finset.range n,
        {w | readArrow hd rds key (runQ s₀ step b j, keysQ s₀ rds step key b j) w = b j} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_range]
    exact arrowsW_prefix_iff hd s₀ rds step key w b n
  rw [he]
  refine Finset.measurableSet_biInter _ fun j _ => ?_
  unfold readArrow
  split_ifs
  · exact (measurable_arrowOf hd).comp ((measurable_pi_apply _).comp (measurable_pi_apply _))
      (measurableSet_singleton _)
  · exact MeasurableSet.const _

/-- **The cylinder formula** (IDLA 74-78, 344-346; FILL). For a release rule run on independent streams of
instructions, the probability that the first `n` arrows read are those of `b` is the product of `1/(2d)` over the
reading steps along `b` (and `0` if `b` is not the junk arrow at a step that reads nothing): the event fixes one
instruction per reading step, and these instructions are distinct (`coordQ_injOn`). It holds for every key function,
the particles for walks (`walksLaw`) and the sites for stacks (`stackLaw`). -/
theorem infinitePi_arrowsW_prefix [Countable K] (b : ℕ → Fin (2 * d)) (n : ℕ) :
    Measure.infinitePi (fun _ : K => driverLaw)
        {w | ∀ j < n, arrowsW hd s₀ rds step key w j = b j} =
      ∏ j ∈ Finset.range n, cylFactor hd s₀ rds step b j := by
  classical
  set E := {w : K → ℕ → ℝ | ∀ j < n, arrowsW hd s₀ rds step key w j = b j} with hE
  by_cases hz : ∃ j < n, rds (runQ s₀ step b j) = false ∧ b j ≠ arrow0 hd
  · -- a step that reads nothing has the junk arrow: the event is empty, and a factor vanishes
    obtain ⟨j, hj, hr, hb⟩ := hz
    have hempty : E = ∅ := by
      ext w
      simp only [hE, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have := (arrowsW_prefix_iff hd s₀ rds step key w b n).1 h j hj
      simp [readArrow, hr] at this
      exact hb this.symm
    rw [hempty, measure_empty]
    refine (Finset.prod_eq_zero (Finset.mem_range.2 hj) ?_).symm
    simp [cylFactor, hr, hb]
  push Not at hz
  -- the reading steps
  set R := (Finset.range n).filter fun j => rds (runQ s₀ step b j) = true with hR
  -- the event fixes the instructions `coordQ b j`, `j ∈ R`
  let t : K × ℕ → Set ℝ := fun p => {v | ∀ j ∈ R, coordQ s₀ rds step key b j = p → arrowOf hd v = b j}
  have hread : ∀ (f : K × ℕ → ℝ) j,
      readArrow hd rds key (runQ s₀ step b j, keysQ s₀ rds step key b j) (MeasurableEquiv.curry K ℕ ℝ f) =
        if rds (runQ s₀ step b j) then arrowOf hd (f (coordQ s₀ rds step key b j)) else arrow0 hd :=
    fun _ _ => rfl
  have hpre : (MeasurableEquiv.curry K ℕ ℝ) ⁻¹' E =
      Set.pi (R.image (coordQ s₀ rds step key b) : Set (K × ℕ)) t := by
    ext f
    rw [Set.mem_preimage, hE, Set.mem_setOf_eq, arrowsW_prefix_iff, Set.mem_pi]
    constructor
    · intro h p _ j' hj' hcj'
      subst hcj'
      have hj'' := Finset.mem_filter.1 hj'
      have := h j' (Finset.mem_range.1 hj''.1)
      rw [hread, if_pos hj''.2] at this
      exact this
    · intro h j hj
      rw [hread]
      by_cases hr : rds (runQ s₀ step b j) = true
      · have hjR : j ∈ R := Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hr⟩
        rw [if_pos hr]
        exact h (coordQ s₀ rds step key b j) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hjR)) j hjR rfl
      · have hr' : rds (runQ s₀ step b j) = false := by simpa using hr
        rw [if_neg hr]
        exact (hz j hj hr').symm
  have hmeasE : MeasurableSet E := measurableSet_arrowsW_prefix hd s₀ rds step key b n
  have hcurry := Measure.infinitePi_map_curry (fun (_ : K) (_ : ℕ) => stepLaw)
  have hμ : Measure.infinitePi (fun _ : K => driverLaw) =
      (Measure.infinitePi fun _ : K × ℕ => stepLaw).map (MeasurableEquiv.curry K ℕ ℝ) := by
    rw [hcurry]
    rfl
  have ht : ∀ p ∈ R.image (coordQ s₀ rds step key b), MeasurableSet (t p) := by
    intro p _
    have : t p = ⋂ j ∈ R, {v | coordQ s₀ rds step key b j = p → arrowOf hd v = b j} := by
      ext v; simp [t]
    rw [this]
    refine Finset.measurableSet_biInter _ fun j _ => ?_
    by_cases hc : coordQ s₀ rds step key b j = p
    · have : {v : ℝ | coordQ s₀ rds step key b j = p → arrowOf hd v = b j} = arrowOf hd ⁻¹' {b j} := by
        ext v; simp [hc]
      rw [this]
      exact measurable_arrowOf hd (measurableSet_singleton _)
    · have : {v : ℝ | coordQ s₀ rds step key b j = p → arrowOf hd v = b j} = Set.univ := by
        ext v; simp [hc]
      rw [this]
      exact MeasurableSet.univ
  have hinj : Set.InjOn (coordQ s₀ rds step key b) (R : Set ℕ) := fun i hi j hj h =>
    coordQ_injOn s₀ rds step key b (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 h
  rw [hμ, Measure.map_apply (MeasurableEquiv.measurable _) hmeasE, hpre, Measure.infinitePi_pi _ ht,
    Finset.prod_image hinj]
  -- each fixed instruction has probability `1/(2d)`
  have hfac : ∀ j ∈ R, stepLaw (t (coordQ s₀ rds step key b j)) = ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
    intro j hj
    have : t (coordQ s₀ rds step key b j) = {v | arrowOf hd v = b j} := by
      ext v
      simp only [t, Set.mem_setOf_eq]
      constructor
      · intro h; exact h j hj rfl
      · intro h j' hj' hc
        rw [hinj hj' hj hc]
        exact h
    rw [this, stepLaw_arrowOf]
  rw [Finset.prod_congr rfl hfac, hR, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j hj => ?_
  by_cases hr : rds (runQ s₀ step b j) = true
  · simp [cylFactor, hr]
  · have hr' : rds (runQ s₀ step b j) = false := by simpa using hr
    simp [cylFactor, hr', hz j (Finset.mem_range.1 hj) hr']

/-- The arrows read form a random variable. -/
theorem measurable_arrowsW [Countable K] : Measurable (arrowsW hd s₀ rds step key) := by
  refine measurable_pi_lambda _ fun n => measurable_to_countable' fun e => ?_
  let ext : (Fin (n + 1) → Fin (2 * d)) → ℕ → Fin (2 * d) := fun c j => if h : j < n + 1 then c ⟨j, h⟩ else arrow0 hd
  have he : (fun w => arrowsW hd s₀ rds step key w n) ⁻¹' {e} =
      ⋃ c : Fin (n + 1) → Fin (2 * d), ⋃ (_ : ext c n = e),
        {w | ∀ j < n + 1, arrowsW hd s₀ rds step key w j = ext c j} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · rintro rfl
      refine ⟨fun j => arrowsW hd s₀ rds step key w j, by simp [ext], fun j hj => by simp only [ext, dif_pos hj]⟩
    · rintro ⟨c, hc, h⟩
      rw [h n (by omega), hc]
  rw [he]
  exact MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ => measurableSet_arrowsW_prefix hd s₀ rds step key _ _

end Reader

/-! ### Laws on sequences of arrows -/

/-- Two finite measures on sequences of arrows that agree on the events "the first `n` arrows are those of `b`" are equal
(the cylinders of a countable product of finite sets). -/
theorem eq_of_prefix {ν₁ ν₂ : Measure (ℕ → Fin (2 * d))} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (hd : 1 ≤ d)
    (h : ∀ (b : ℕ → Fin (2 * d)) (n : ℕ), ν₁ {a | ∀ j < n, a j = b j} = ν₂ {a | ∀ j < n, a j = b j}) :
    ν₁ = ν₂ := by
  have hrange : ∀ n, ν₁.map (Finset.range n).restrict = ν₂.map (Finset.range n).restrict := by
    intro n
    refine Measure.ext_of_singleton fun (c : ↥(Finset.range n) → Fin (2 * d)) => ?_
    let b : ℕ → Fin (2 * d) := fun j => if h : j < n then c ⟨j, Finset.mem_range.2 h⟩ else arrow0 hd
    have hpre : ((Finset.range n).restrict : (ℕ → Fin (2 * d)) → (↥(Finset.range n) → Fin (2 * d))) ⁻¹' {c} =
        {a : ℕ → Fin (2 * d) | ∀ j < n, a j = b j} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro rfl j hj
        simp [b, hj]
      · intro ha
        funext i
        have := ha i.1 (Finset.mem_range.1 i.2)
        simpa [b, Finset.mem_range.1 i.2] using this
    have hmr : Measurable ((Finset.range n).restrict : (ℕ → Fin (2 * d)) → (↥(Finset.range n) → Fin (2 * d))) :=
      Finset.measurable_restrict _
    rw [Measure.map_apply hmr (measurableSet_singleton c), Measure.map_apply hmr (measurableSet_singleton c), hpre]
    exact h b n
  have hP : IsProjectiveLimit ν₁ (fun I : Finset ℕ => ν₂.map I.restrict) := by
    intro I
    show ν₁.map I.restrict = ν₂.map I.restrict
    have hI : I ⊆ Finset.range (I.sup id + 1) := fun i hi =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    rw [← Finset.restrict₂_comp_restrict hI, ← Measure.map_map (Finset.measurable_restrict₂ _)
      (Finset.measurable_restrict _), ← Measure.map_map (Finset.measurable_restrict₂ _)
      (Finset.measurable_restrict _), hrange]
  exact hP.unique fun _ => rfl

section Reader

variable {S K K' : Type*} (hd : 1 ≤ d) (s₀ : S) (rds : S → Bool) (step : S → Fin (2 * d) → S)

/-- The law of the arrows read by a release rule does not depend on the key function: it is the same for walks
(streams indexed by particles) and for stacks (streams indexed by sites). FILL (IDLA 74-78, 344-346), from the cylinder
formula `infinitePi_arrowsW_prefix`. -/
theorem map_arrowsW_eq [Countable K] [DecidableEq K] [Countable K'] [DecidableEq K'] (key : S → K) (key' : S → K') :
    (Measure.infinitePi fun _ : K => driverLaw).map (arrowsW hd s₀ rds step key) =
      (Measure.infinitePi fun _ : K' => driverLaw).map (arrowsW hd s₀ rds step key') := by
  refine eq_of_prefix hd fun b n => ?_
  have hm : MeasurableSet {a : ℕ → Fin (2 * d) | ∀ j < n, a j = b j} := by
    have : {a : ℕ → Fin (2 * d) | ∀ j < n, a j = b j} = ⋂ j ∈ Finset.range n, {a | a j = b j} := by
      ext a; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ => measurable_pi_apply j (measurableSet_singleton _)
  rw [Measure.map_apply (measurable_arrowsW hd s₀ rds step key) hm,
    Measure.map_apply (measurable_arrowsW hd s₀ rds step key') hm]
  exact (infinitePi_arrowsW_prefix hd s₀ rds step key b n).trans
    (infinitePi_arrowsW_prefix hd s₀ rds step key' b n).symm

end Reader

/-- A set of sequences of arrows decided by the first `n` arrows is measurable. -/
theorem measurableSet_of_prefix (hd : 1 ≤ d) {E : Set (ℕ → Fin (2 * d))} (n : ℕ)
    (hE : ∀ a a', (∀ j < n, a j = a' j) → a ∈ E → a' ∈ E) : MeasurableSet E := by
  let ext : (Fin n → Fin (2 * d)) → ℕ → Fin (2 * d) := fun c j => if h : j < n then c ⟨j, h⟩ else arrow0 hd
  have he : E = ⋃ c : Fin n → Fin (2 * d), ⋃ (_ : ext c ∈ E), {a | ∀ j < n, a j = ext c j} := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro ha
      exact ⟨fun j => a j, hE a _ (fun j hj => by simp only [ext, dif_pos hj]) ha,
        fun j hj => by simp only [ext, dif_pos hj]⟩
    · rintro ⟨c, hc, h⟩
      exact hE _ a (fun j hj => (h j hj).symm) hc
  rw [he]
  refine MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ => ?_
  have : {a : ℕ → Fin (2 * d) | ∀ j < n, a j = ext c j} = ⋂ j ∈ Finset.range n, {a | a j = ext c j} := by
    ext a; simp
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ => measurable_pi_apply j (measurableSet_singleton _)

/-! ### The release rule of the paused process and its restart -/

/-- The state of the release of `N` particles by the paused process and the restart (IDLA 222-225, 341-344): the current
segment `seg` (for `seg < N`, particle `seg` walks in the paused process; for `N ≤ seg < 2N`, particle `seg - N` is
restarted; at `seg = 2N` the release is over), the positions `ptcl` of the particles, and the particles that have
settled. -/
structure RelState (d : ℕ) where
  /-- The current segment. -/
  seg : ℕ
  /-- The positions of the particles. -/
  ptcl : ℕ → Fin d → ℤ
  /-- The particles that have settled. -/
  settled : Finset ℕ

namespace RelState

/-- The particle of the current segment. -/
def cur (N : ℕ) (st : RelState d) : ℕ := if st.seg < N then st.seg else st.seg - N

/-- The occupied sites: the sites of the settled particles. -/
def occ (st : RelState d) : Finset (Fin d → ℤ) := st.settled.image st.ptcl

theorem cur_mk (N : ℕ) (st : RelState d) (p : ℕ → Fin d → ℤ) (S : Finset ℕ) :
    cur N (⟨st.seg, p, S⟩ : RelState d) = st.cur N := rfl

end RelState

/-- The release reads an arrow when the particle of the current segment has not settled and stands on an occupied
site. -/
def relReads (N : ℕ) (st : RelState d) : Bool :=
  decide (st.seg < 2 * N ∧ st.cur N ∉ st.settled ∧ st.ptcl (st.cur N) ∈ st.occ)

open Classical in
/-- One step of the release by the paused process (settling set `B`) and the restart, with the arrow `e`, which is used
only when the state reads (`relReads`). The particle of the current segment moves along `e` if it stands on an occupied
site; otherwise its segment ends: in the paused process it settles there if the site is in `B` and is paused there
otherwise (IDLA 223-225), in the restart it settles there (IDLA 342-343). The segment of a particle that settled in the
paused process is skipped. With `B = univ` nobody is paused: the particles are released one at a time (IDLA 3-5). -/
noncomputable def relStep (B : Set (Fin d → ℤ)) (N : ℕ) (st : RelState d) (e : Fin (2 * d)) : RelState d :=
  if st.seg < 2 * N ∧ st.cur N ∉ st.settled then
    if st.ptcl (st.cur N) ∈ st.occ then
      ⟨st.seg, Function.update st.ptcl (st.cur N) ((zd d).head (st.ptcl (st.cur N)) e), st.settled⟩
    else
      ⟨st.seg + 1, st.ptcl,
        if N ≤ st.seg ∨ st.ptcl (st.cur N) ∈ B then insert (st.cur N) st.settled else st.settled⟩
  else if st.seg < 2 * N then ⟨st.seg + 1, st.ptcl, st.settled⟩ else st

/-- The initial state: particle `i` at its starting site `s i`, nothing settled. -/
def relInit (s : ℕ → Fin d → ℤ) : RelState d := ⟨0, s, ∅⟩

open Classical in
/-- The occupied set at the end of the release run on the arrows `a` (the junk value `∅` if the release does not end,
an event of probability zero). -/
noncomputable def relOut (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) (a : ℕ → Fin (2 * d)) :
    Finset (Fin d → ℤ) :=
  if h : ∃ n, 2 * N ≤ (runQ (relInit s) (relStep B N) a n).seg then
    (runQ (relInit s) (relStep B N) a (Nat.find h)).occ
  else ∅

section Step

variable (B : Set (Fin d → ℤ)) (N : ℕ)

theorem relReads_iff (st : RelState d) :
    relReads N st = true ↔ st.seg < 2 * N ∧ st.cur N ∉ st.settled ∧ st.ptcl (st.cur N) ∈ st.occ := by
  unfold relReads
  exact decide_eq_true_iff

theorem relStep_of_reads {st : RelState d} (h : relReads N st = true) (e : Fin (2 * d)) :
    relStep B N st e =
      ⟨st.seg, Function.update st.ptcl (st.cur N) ((zd d).head (st.ptcl (st.cur N)) e), st.settled⟩ := by
  obtain ⟨h1, h2, h3⟩ := (relReads_iff N st).1 h
  unfold relStep
  rw [if_pos ⟨h1, h2⟩, if_pos h3]

open Classical in
theorem relStep_of_end {st : RelState d} (h1 : st.seg < 2 * N) (h2 : st.cur N ∉ st.settled)
    (h3 : st.ptcl (st.cur N) ∉ st.occ) (e : Fin (2 * d)) :
    relStep B N st e = ⟨st.seg + 1, st.ptcl,
      if N ≤ st.seg ∨ st.ptcl (st.cur N) ∈ B then insert (st.cur N) st.settled else st.settled⟩ := by
  unfold relStep
  rw [if_pos ⟨h1, h2⟩, if_neg h3]

theorem relStep_of_skip {st : RelState d} (h1 : st.seg < 2 * N) (h2 : st.cur N ∈ st.settled)
    (e : Fin (2 * d)) : relStep B N st e = ⟨st.seg + 1, st.ptcl, st.settled⟩ := by
  unfold relStep
  rw [if_neg (fun h => h.2 h2), if_pos h1]

theorem relStep_of_done {st : RelState d} (h1 : ¬ st.seg < 2 * N) (e : Fin (2 * d)) : relStep B N st e = st := by
  unfold relStep
  rw [if_neg (fun h => h1 h.1), if_neg h1]

theorem relReads_of_end {st : RelState d} (h3 : st.ptcl (st.cur N) ∉ st.occ) : relReads N st = false := by
  by_contra h
  exact h3 ((relReads_iff N st).1 (by simpa using h)).2.2

theorem relReads_of_skip {st : RelState d} (h2 : st.cur N ∈ st.settled) : relReads N st = false := by
  by_contra h
  exact ((relReads_iff N st).1 (by simpa using h)).2.1 h2

theorem relStep_ptcl_of_not_reads {st : RelState d} (h : relReads N st = false) (e : Fin (2 * d)) :
    (relStep B N st e).ptcl = st.ptcl := by
  by_cases h1 : st.seg < 2 * N
  · by_cases h2 : st.cur N ∈ st.settled
    · rw [relStep_of_skip B N h1 h2]
    · have h3 : st.ptcl (st.cur N) ∉ st.occ := fun h3 => by
        have := (relReads_iff N st).2 ⟨h1, h2, h3⟩
        rw [h] at this
        exact Bool.false_ne_true this
      rw [relStep_of_end B N h1 h2 h3]
  · rw [relStep_of_done B N h1]

/-- Settling a particle that has not settled adds its site to the occupied set. -/
theorem occ_settle {st : RelState d} {k : ℕ} (hk : k ∉ st.settled) (a : ℕ) (v : Fin d → ℤ) :
    (⟨a, Function.update st.ptcl k v, insert k st.settled⟩ : RelState d).occ = insert v st.occ := by
  unfold RelState.occ
  rw [Finset.image_insert]
  dsimp only
  rw [Function.update_self]
  congr 1
  refine Finset.image_congr fun i hi => ?_
  have : i ≠ k := fun h => hk (h ▸ hi)
  simp [Function.update_of_ne this]

/-- Moving a particle that has not settled does not change the occupied set. -/
theorem occ_update {st : RelState d} {k : ℕ} (hk : k ∉ st.settled) (a : ℕ) (v : Fin d → ℤ) :
    (⟨a, Function.update st.ptcl k v, st.settled⟩ : RelState d).occ = st.occ := by
  refine Finset.image_congr fun i hi => ?_
  have : i ≠ k := fun h => hk (h ▸ hi)
  simp [Function.update_of_ne this]

/-- The release is over at segment `2N`: the state no longer changes. -/
theorem runQ_relStep_done (s : ℕ → Fin d → ℤ) (a : ℕ → Fin (2 * d)) {m : ℕ}
    (h : 2 * N ≤ (runQ (relInit s) (relStep B N) a m).seg) (t : ℕ) :
    runQ (relInit s) (relStep B N) a (m + t) = runQ (relInit s) (relStep B N) a m := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show relStep B N (runQ (relInit s) (relStep B N) a (m + t)) (a (m + t)) = _
    rw [ih, relStep_of_done B N (by omega)]

theorem relOut_eq (s : ℕ → Fin d → ℤ) (a : ℕ → Fin (2 * d)) {n : ℕ}
    (h : 2 * N ≤ (runQ (relInit s) (relStep B N) a n).seg) :
    relOut B s N a = (runQ (relInit s) (relStep B N) a n).occ := by
  have hex : ∃ n, 2 * N ≤ (runQ (relInit s) (relStep B N) a n).seg := ⟨n, h⟩
  unfold relOut
  rw [dif_pos hex]
  have hle : Nat.find hex ≤ n := Nat.find_min' hex h
  have := runQ_relStep_done B N s a (Nat.find_spec hex) (n - Nat.find hex)
  rw [Nat.add_sub_cancel' hle] at this
  rw [this]

theorem measurable_relOut (hd : 1 ≤ d) (s : ℕ → Fin d → ℤ) : Measurable (relOut B s N) := by
  refine measurable_to_countable' fun F => ?_
  have he : relOut B s N ⁻¹' {F} =
      (⋃ n, {a | 2 * N ≤ (runQ (relInit s) (relStep B N) a n).seg ∧
        (runQ (relInit s) (relStep B N) a n).occ = F}) ∪
      ((⋂ n, {a | ¬ 2 * N ≤ (runQ (relInit s) (relStep B N) a n).seg}) ∩ {_a | (∅ : Finset (Fin d → ℤ)) = F}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq,
      Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro ha
      by_cases hex : ∃ n, 2 * N ≤ (runQ (relInit s) (relStep B N) a n).seg
      · obtain ⟨n, hn⟩ := hex
        exact Or.inl ⟨n, hn, (relOut_eq B N s a hn).symm.trans ha⟩
      · push Not at hex
        refine Or.inr ⟨fun n => by have := hex n; omega, ?_⟩
        rw [← ha]
        unfold relOut
        rw [dif_neg (by push Not; exact hex)]
    · rintro (⟨n, hn, hF⟩ | ⟨hn, hF⟩)
      · rw [relOut_eq B N s a hn, hF]
      · unfold relOut
        rw [dif_neg (by push Not; intro n; have := hn n; omega), hF]
  rw [he]
  refine MeasurableSet.union (MeasurableSet.iUnion fun n => measurableSet_of_prefix hd n fun a a' h ha => ?_)
    (MeasurableSet.inter (MeasurableSet.iInter fun n => measurableSet_of_prefix hd n fun a a' h ha => ?_)
      (MeasurableSet.const _))
  · rwa [Set.mem_setOf_eq, ← runQ_congr (relInit s) (relStep B N) h]
  · rwa [Set.mem_setOf_eq, ← runQ_congr (relInit s) (relStep B N) h]

end Step

end LaplacianGrowth.IDLA
