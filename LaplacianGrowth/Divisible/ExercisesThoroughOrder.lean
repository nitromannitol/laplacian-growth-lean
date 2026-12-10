import LaplacianGrowth.Divisible.ExercisesThoroughFinite
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Toppling only a finite proper set: the odometer does not depend on the order (`x.subset-thorough` (b))

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.subset-thorough`, lines 4702-4733. Only vertices of the
finite proper set `S = V_*` are toppled, each of them in infinitely many rounds. The steps of the solution:

* the family `𝓕_{σ_0, V_*}` (`roundF`, lines 4702-4708);
* the odometer belongs to the family (`roundLim_mem_roundF`, lines 4709-4713): it is supported on `V_*`, it is finite
  (part (a)), and the final mass of a vertex of `V_*` is at most `1`;
* every member of the family bounds the odometers: for sequential toppling the mass just after the toppling that
  would first exceed `f` is `1` (`mass_after_toppling`, `sequence_le_of_mem_roundF`, lines 4714-4719); for parallel
  toppling by the update rule (`roundOdometer_le_of_mem_roundF`, lines 4720-4729);
* each of two odometers is at most the other (`iSup_roundOdometer_eq`, lines 4730-4732).
-/

universe u

open Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.Digraph.Rounds

variable {V : Type u} (G : Digraph V)

/-- Solution lines 4702-4708: the family `𝓕_{σ_0, V_*}` of the functions `f : V → [0, ∞)` with `f = 0` on `V \ V_*`
and `σ_0 + Δf ≤ 1` on `V_*`. -/
def roundF (σ : V → ℝ) (S : Set V) : Set (V → ℝ) :=
  {f | (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ S → f x = 0) ∧ ∀ x ∈ S, σ x + G.laplacian f x ≤ 1}

/-- The odometer `u_∞ = lim_k u_k` of the rounds, as a real function (the value is `0` where the limit is infinite). -/
noncomputable def roundLim (σ : V → ℝ) (A : ℕ → Set V) (x : V) : ℝ :=
  (⨆ k, ENNReal.ofReal (roundOdometer G σ A k x)).toReal

/-- Solution lines 4720-4729, parallel toppling: every `f ∈ 𝓕_{σ_0, V_*}` bounds the odometers `u_k` when only vertices
of `V_*` are toppled. A vertex of the round `k` gets the odometer `max {u_k(x), (σ_0(x) - 1 + ∑_{w ∼ x} u_k(w)) / deg x}`, which
is at most the same expression for `f`, that is `f(x)`. -/
theorem roundOdometer_le_of_mem_roundF (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (A : ℕ → Set V) (S : Set V)
    (hA : ∀ k, A k ⊆ S) {f : V → ℝ} (hf : f ∈ roundF G σ S) (k : ℕ) : ∀ x, roundOdometer G σ A k x ≤ f x := by
  obtain ⟨hf0, -, hf1⟩ := hf
  induction k with
  | zero =>
    intro x
    rw [roundOdometer_zero]
    exact hf0 x
  | succ k ih =>
    intro x
    by_cases hx : x ∈ A k
    · have hD : (0 : ℝ) < G.deg x := Nat.cast_pos.mpr (hdeg x)
      have hup : roundOdometer G σ A (k + 1) x = G.divUpdate σ (roundOdometer G σ A k) x := by
        rw [roundOdometer_succ_of_mem G σ A k hx, divUpdate, roundConfig_apply, G.laplacian_apply_eq]
        exact divTop_alg _ _ _ _ hD
      rw [hup]
      calc G.divUpdate σ (roundOdometer G σ A k) x ≤ G.divUpdate σ f x :=
            G.divUpdate_mono σ (Pi.le_def.2 ih) x
        _ = f x := (G.divUpdate_eq_iff σ f x (hdeg x)).2 (hf1 x (hA k hx))
    · rw [roundOdometer_succ_of_notMem G σ A k hx]
      exact ih x

/-- Solution line 4717: immediately after the toppling of an unstable vertex `v_k` of a toppling sequence, the mass at
`v_k` is `1`. -/
theorem mass_after_toppling (hsimple : G.IsSimple) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (v : ℕ → V) (k : ℕ)
    (h : 1 < roundConfig G σ (fun j => ({v j} : Set V)) k (v k)) : roundConfig G σ (fun j => ({v j} : Set V)) (k + 1) (v k) = 1 := by
  have hD : (0 : ℝ) < G.deg (v k) := Nat.cast_pos.mpr (hdeg (v k))
  have hw : roundOdometer G σ (fun j => ({v j} : Set V)) (k + 1) (v k) =
      roundOdometer G σ (fun j => ({v j} : Set V)) k (v k) + (roundConfig G σ (fun j => ({v j} : Set V)) k (v k) - 1) / G.deg (v k) := by
    rw [roundOdometer_succ_of_mem G σ (fun j => ({v j} : Set V)) k (Set.mem_singleton (v k)),
      max_eq_left (show (0 : ℝ) ≤ roundConfig G σ (fun j => ({v j} : Set V)) k (v k) - 1 by linarith)]
  have hn : ∀ i : Fin (G.deg (v k)), roundOdometer G σ (fun j => ({v j} : Set V)) (k + 1) (G.head (v k) i) =
      roundOdometer G σ (fun j => ({v j} : Set V)) k (G.head (v k) i) := fun i =>
    roundOdometer_succ_of_notMem G σ (fun j => ({v j} : Set V)) k fun hmem => hsimple.1 (v k) i hmem
  have hk : roundConfig G σ (fun j => ({v j} : Set V)) k (v k) = σ (v k) +
      (∑ i : Fin (G.deg (v k)), roundOdometer G σ (fun j => ({v j} : Set V)) k (G.head (v k) i) -
        G.deg (v k) * roundOdometer G σ (fun j => ({v j} : Set V)) k (v k)) := by
    rw [roundConfig_apply, G.laplacian_apply_eq]
  rw [roundConfig_apply, G.laplacian_apply_eq, hw, Finset.sum_congr rfl fun i _ => hn i, hk, mul_add,
    rnd_mul_div_cancel _ _ hD]
  ring

/-- Solution lines 4714-4719, sequential toppling: every `f ∈ 𝓕_{σ_0, V_*}` bounds the odometers `u_k` of a toppling
sequence in `V_*`. Suppose the odometer first exceeds `f` when `v ∈ V_*` topples. Immediately after that toppling the
mass at `v` is `1`, so by the identity `σ_k = σ_0 + Δu_k` and the inequalities `u_{k-1} ≤ f` and `σ_0 + Δf ≤ 1` we
have `u_k(v) ≤ f(v)`. -/
theorem sequence_le_of_mem_roundF (hsimple : G.IsSimple) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (v : ℕ → V)
    (S : Set V) (hv : ∀ k, v k ∈ S) {f : V → ℝ} (hf : f ∈ roundF G σ S) (k : ℕ) :
    ∀ x, roundOdometer G σ (fun j => ({v j} : Set V)) k x ≤ f x := by
  obtain ⟨hf0, -, hf1⟩ := hf
  induction k with
  | zero =>
    intro x
    rw [roundOdometer_zero]
    exact hf0 x
  | succ k ih =>
    intro x
    by_cases hx : x ∈ (fun j => ({v j} : Set V)) k
    · have hxv : x = v k := hx
      rw [hxv]
      by_cases hst : roundConfig G σ (fun j => ({v j} : Set V)) k (v k) ≤ 1
      · rw [roundOdometer_succ_of_mem G σ (fun j => ({v j} : Set V)) k (Set.mem_singleton (v k)),
          max_eq_right (show roundConfig G σ (fun j => ({v j} : Set V)) k (v k) - 1 ≤ 0 by linarith), zero_div, add_zero]
        exact ih (v k)
      · have hD : (0 : ℝ) < G.deg (v k) := Nat.cast_pos.mpr (hdeg (v k))
        have hone := mass_after_toppling G hsimple hdeg σ v k (not_le.1 hst)
        have hn : ∀ i : Fin (G.deg (v k)), roundOdometer G σ (fun j => ({v j} : Set V)) (k + 1) (G.head (v k) i) =
            roundOdometer G σ (fun j => ({v j} : Set V)) k (G.head (v k) i) := fun i =>
          roundOdometer_succ_of_notMem G σ (fun j => ({v j} : Set V)) k fun hmem => hsimple.1 (v k) i hmem
        rw [roundConfig_apply, G.laplacian_apply_eq, Finset.sum_congr rfl fun i _ => hn i] at hone
        have hsum : ∑ i : Fin (G.deg (v k)), roundOdometer G σ (fun j => ({v j} : Set V)) k (G.head (v k) i) ≤
            ∑ i : Fin (G.deg (v k)), f (G.head (v k) i) := Finset.sum_le_sum fun i _ => ih _
        have hfw := hf1 (v k) (hv k)
        rw [G.laplacian_apply_eq] at hfw
        have hmul : (G.deg (v k) : ℝ) * roundOdometer G σ (fun j => ({v j} : Set V)) (k + 1) (v k) ≤ G.deg (v k) * f (v k) := by
          linarith
        exact le_of_mul_le_mul_left hmul hD
    · rw [roundOdometer_succ_of_notMem G σ (fun j => ({v j} : Set V)) k hx]
      exact ih x

/-- With a finite limit, `u_k(y)` converges to `u_∞(y)` (monotone, bounded). -/
theorem tendsto_roundOdometer (σ : V → ℝ) (A : ℕ → Set V) {y : V}
    (hfin : ⨆ k, ENNReal.ofReal (roundOdometer G σ A k y) < ⊤) :
    Tendsto (fun k => roundOdometer G σ A k y) atTop (𝓝 (roundLim G σ A y)) := by
  have hmono : Monotone (fun k => ENNReal.ofReal (roundOdometer G σ A k y)) := fun _ _ hab =>
    ENNReal.ofReal_le_ofReal (roundOdometer_mono G σ A y hab)
  have h1 : Tendsto (fun k => ENNReal.ofReal (roundOdometer G σ A k y)) atTop
      (𝓝 (⨆ k, ENNReal.ofReal (roundOdometer G σ A k y))) := tendsto_atTop_iSup hmono
  have h2 := (ENNReal.tendsto_toReal hfin.ne).comp h1
  refine h2.congr fun k => ?_
  exact ENNReal.toReal_ofReal (roundOdometer_nonneg G σ A k y)

/-- With a finite odometer, `σ_k → σ_0 + Δu_∞` pointwise (by local finiteness). -/
theorem tendsto_roundConfig (σ : V → ℝ) (A : ℕ → Set V)
    (hfin : ∀ y, ⨆ k, ENNReal.ofReal (roundOdometer G σ A k y) < ⊤) (x : V) :
    Tendsto (fun k => roundConfig G σ A k x) atTop (𝓝 (σ x + G.laplacian (roundLim G σ A) x)) := by
  have key : Tendsto (fun k => σ x + ((∑ i : Fin (G.deg x), roundOdometer G σ A k (G.head x i))
      - (G.deg x : ℝ) * roundOdometer G σ A k x)) atTop
      (𝓝 (σ x + ((∑ i : Fin (G.deg x), roundLim G σ A (G.head x i))
        - (G.deg x : ℝ) * roundLim G σ A x))) :=
    tendsto_const_nhds.add
      ((tendsto_finsetSum Finset.univ fun i _ => tendsto_roundOdometer G σ A (hfin (G.head x i))).sub
        ((tendsto_roundOdometer G σ A (hfin x)).const_mul (G.deg x : ℝ)))
  have e : (fun k => roundConfig G σ A k x) = fun k => σ x + ((∑ i : Fin (G.deg x), roundOdometer G σ A k (G.head x i))
      - (G.deg x : ℝ) * roundOdometer G σ A k x) := by
    funext k
    rw [roundConfig_apply, G.laplacian_apply_eq]
  rw [e, G.laplacian_apply_eq]
  exact key

/-- Solution lines 4709-4713: the odometer belongs to `𝓕_{σ_0, V_*}`. It is supported on `V_*`; it is finite; and
the final mass of a vertex of `V_*` is at most `1`, since the mass of a vertex toppled infinitely often does not stay
above a level `c > 1` (hypothesis `hmass`, proved separately for sequential and for parallel toppling). -/
theorem roundLim_mem_roundF (σ : V → ℝ) (A : ℕ → Set V) (S : Set V) (hA : ∀ k, A k ⊆ S)
    (hfin : ∀ y, ⨆ k, ENNReal.ofReal (roundOdometer G σ A k y) < ⊤)
    (hmass : ∀ w ∈ S, ∀ c : ℝ, 1 < c → ¬ ∃ K, ∀ k, K ≤ k → c ≤ roundConfig G σ A k w) :
    roundLim G σ A ∈ roundF G σ S := by
  refine ⟨fun _ => ENNReal.toReal_nonneg, fun x hx => ?_, fun x hx => ?_⟩
  · have h0 : ∀ k, roundOdometer G σ A k x = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [roundOdometer_succ_of_notMem G σ A k (fun h => hx (hA k h)), ih]
    have h1 : ⨆ k, ENNReal.ofReal (roundOdometer G σ A k x) = 0 :=
      nonpos_iff_eq_zero.1 (iSup_le fun k => by rw [h0 k, ENNReal.ofReal_zero])
    show (⨆ k, ENNReal.ofReal (roundOdometer G σ A k x)).toReal = 0
    rw [h1]
    simp
  · by_contra hgt
    have hlt : 1 < σ x + G.laplacian (roundLim G σ A) x := not_le.1 hgt
    have hc1 : 1 < (1 + (σ x + G.laplacian (roundLim G σ A) x)) / 2 := by linarith
    have hc2 : (1 + (σ x + G.laplacian (roundLim G σ A) x)) / 2 < σ x + G.laplacian (roundLim G σ A) x := by
      linarith
    have hev := (tendsto_roundConfig G σ A hfin x).eventually_const_le hc2
    exact hmass x hx _ hc1 (Filter.eventually_atTop.1 hev)

/-- Solution lines 4730-4732: both odometers are bounded by every member of the family, and each odometer belongs to
it, so each is at most the other, and they agree. -/
theorem iSup_roundOdometer_eq (σ : V → ℝ) (A A' : ℕ → Set V)
    (hfin : ∀ y, ⨆ k, ENNReal.ofReal (roundOdometer G σ A k y) < ⊤)
    (hfin' : ∀ y, ⨆ k, ENNReal.ofReal (roundOdometer G σ A' k y) < ⊤)
    (hb : ∀ k x, roundOdometer G σ A k x ≤ roundLim G σ A' x)
    (hb' : ∀ k x, roundOdometer G σ A' k x ≤ roundLim G σ A x) (x : V) :
    ⨆ k, ENNReal.ofReal (roundOdometer G σ A k x) = ⨆ k, ENNReal.ofReal (roundOdometer G σ A' k x) := by
  have h1 : ⨆ k, ENNReal.ofReal (roundOdometer G σ A k x) ≤ ENNReal.ofReal (roundLim G σ A' x) :=
    iSup_le fun k => ENNReal.ofReal_le_ofReal (hb k x)
  have h2 : ⨆ k, ENNReal.ofReal (roundOdometer G σ A' k x) ≤ ENNReal.ofReal (roundLim G σ A x) :=
    iSup_le fun k => ENNReal.ofReal_le_ofReal (hb' k x)
  have e1 : ENNReal.ofReal (roundLim G σ A' x) = ⨆ k, ENNReal.ofReal (roundOdometer G σ A' k x) :=
    ENNReal.ofReal_toReal (hfin' x).ne
  have e2 : ENNReal.ofReal (roundLim G σ A x) = ⨆ k, ENNReal.ofReal (roundOdometer G σ A k x) :=
    ENNReal.ofReal_toReal (hfin x).ne
  exact le_antisymm (h1.trans e1.le) (h2.trans e2.le)

/-! ### Toppling sequences and parallel toppling on `V_*` -/

/-- The rounds of one vertex of a sequence that topples only vertices of `S` are inside `S`. -/
theorem singleton_rounds_subset (v : ℕ → V) (S : Set V) (hv : ∀ k, v k ∈ S) :
    ∀ k, (fun j => ({v j} : Set V)) k ⊆ S := by
  intro k y hy
  have hy' : y = v k := hy
  rw [hy']
  exact hv k

/-- A toppling sequence that topples only vertices of the finite proper set `S = V_*`, each infinitely often: the
odometer is finite (part (a)) and belongs to `𝓕_{σ_0, V_*}` (solution lines 4709-4711, "since every vertex of `V_*`
is toppled infinitely often, its final mass is at most `1`"). -/
theorem sequence_roundLim_mem [DecidableEq V] [Nontrivial V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (σ : V → ℝ) (v : ℕ → V) (S : Set V) (hS : ∀ y, y ∈ S ↔ {k | v k = y}.Infinite)
    (hfin : S.Finite) (hne : S ≠ Set.univ) (hv : ∀ k, v k ∈ S) :
    (∀ y, ⨆ k, ENNReal.ofReal (roundOdometer G σ (fun j => {v j}) k y) < ⊤) ∧
      roundLim G σ (fun j => {v j}) ∈ roundF G σ S := by
  have hSeq : S = {x | {k | v k = x}.Infinite} := Set.ext hS
  subst hSeq
  have hfin' : ∀ y, ⨆ k, ENNReal.ofReal (roundOdometer G σ (fun j => {v j}) k y) < ⊤ := fun y =>
    iSup_ofReal_lt_top (sequence_bounded G hsimple hsymm hc σ v hfin hne y)
  refine ⟨hfin', roundLim_mem_roundF G σ _ _ (singleton_rounds_subset v _ hv) hfin' fun _ hw c hc' => ?_⟩
  exact sequence_mass_not_above G hsimple (G.one_le_deg_of_isStronglyConnected hc) σ v hw c hc'

/-- Parallel toppling on the finite proper set `S`: the odometer is finite (part (a)) and belongs to
`𝓕_{σ_0, V_*}` (solution lines 4711-4713, "under parallel toppling the odometer is finite, so the masses emitted tend
to zero, which gives the same conclusion"). -/
theorem const_roundLim_mem [DecidableEq V] [Nontrivial V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (σ : V → ℝ) (S : Set V) (hfin : S.Finite) (hne : S ≠ Set.univ) :
    (∀ y, ⨆ k, ENNReal.ofReal (roundOdometer G σ (fun _ => S) k y) < ⊤) ∧
      roundLim G σ (fun _ => S) ∈ roundF G σ S := by
  have hdeg := G.one_le_deg_of_isStronglyConnected hc
  have hS : ∀ y, y ∈ S ↔ {k : ℕ | y ∈ (fun _ : ℕ => S) k}.Infinite := by
    intro y
    constructor
    · intro hy
      exact Set.infinite_univ.mono fun _ _ => hy
    · intro h
      obtain ⟨k, hk⟩ := h.nonempty
      exact hk
  have hb : ∀ y, ∃ C : ℝ, ∀ k, roundOdometer G σ (fun _ => S) k y ≤ C := fun y =>
    roundOdometer_bounded G hsimple hsymm hc σ (fun _ => S) S hS hfin hne
      (fun _ hw hb => rounds_mass_not_above G hdeg σ _ hw hb 2 one_lt_two) y
  have hfin' : ∀ y, ⨆ k, ENNReal.ofReal (roundOdometer G σ (fun _ => S) k y) < ⊤ := fun y =>
    iSup_ofReal_lt_top (hb y)
  refine ⟨hfin', roundLim_mem_roundF G σ _ S (fun _ => Set.Subset.refl S) hfin' fun w hw c hc' => ?_⟩
  exact rounds_mass_not_above G hdeg σ _ ((hS w).1 hw) (hb w) c hc'

/-- `x.subset-thorough` (b), first claim: if only vertices of `V_*` are toppled, the odometer `u_∞` does not depend
on their order. -/
theorem divOdometerLim_eq_of_same [DecidableEq V] [Nontrivial V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (σ : V → ℝ) (v v' : ℕ → V) (hfin : {x | {k | v k = x}.Infinite}.Finite)
    (hne : {x | {k | v k = x}.Infinite} ≠ Set.univ) (hv : ∀ k, {j | v j = v k}.Infinite)
    (hsame : ∀ x, {k | v' k = x}.Infinite ↔ {k | v k = x}.Infinite) (hv' : ∀ k, {j | v' j = v' k}.Infinite)
    (x : V) : G.divOdometerLim σ v' x = G.divOdometerLim σ v x := by
  have hdeg := G.one_le_deg_of_isStronglyConnected hc
  obtain ⟨h1, h2⟩ := sequence_roundLim_mem G hsimple hsymm hc σ v {x | {k | v k = x}.Infinite}
    (fun _ => Iff.rfl) hfin hne hv
  obtain ⟨h1', h2'⟩ := sequence_roundLim_mem G hsimple hsymm hc σ v' {x | {k | v k = x}.Infinite}
    (fun y => (hsame y).symm) hfin hne (fun k => (hsame (v' k)).1 (hv' k))
  rw [divOdometerLim_eq_rounds G σ v' x, divOdometerLim_eq_rounds G σ v x]
  exact iSup_roundOdometer_eq G σ (fun j => ({v' j} : Set V)) (fun j => ({v j} : Set V)) h1' h1
    (fun k y => sequence_le_of_mem_roundF G hsimple hdeg σ v' _ (fun j => (hsame (v' j)).1 (hv' j)) h2 k y)
    (fun k y => sequence_le_of_mem_roundF G hsimple hdeg σ v _ hv h2' k y) x

/-- `x.subset-thorough` (b), second claim: if only vertices of `V_*` are toppled, the odometer `u_∞` agrees with the
odometer from parallel toppling on `V_*`. -/
theorem divOdometerLim_eq_inside [DecidableEq V] [Nontrivial V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (σ : V → ℝ) (v : ℕ → V) (hfin : {x | {k | v k = x}.Infinite}.Finite)
    (hne : {x | {k | v k = x}.Infinite} ≠ Set.univ) (hv : ∀ k, {j | v j = v k}.Infinite) (x : V) :
    G.divOdometerLim σ v x =
      ⨆ k, ENNReal.ofReal (Nest.insideOdometer G {y | {k | v k = y}.Infinite} σ 0 k x) := by
  have hdeg := G.one_le_deg_of_isStronglyConnected hc
  obtain ⟨h1, h2⟩ := sequence_roundLim_mem G hsimple hsymm hc σ v {x | {k | v k = x}.Infinite}
    (fun _ => Iff.rfl) hfin hne hv
  obtain ⟨h1', h2'⟩ := const_roundLim_mem G hsimple hsymm hc σ {x | {k | v k = x}.Infinite} hfin hne
  have h := iSup_roundOdometer_eq G σ (fun j => ({v j} : Set V)) (fun _ => {x | {k | v k = x}.Infinite}) h1 h1'
    (fun k y => sequence_le_of_mem_roundF G hsimple hdeg σ v _ hv h2' k y)
    (fun k y => roundOdometer_le_of_mem_roundF G hdeg σ (fun _ => {x | {k | v k = x}.Infinite}) _
      (fun _ => Set.Subset.refl _) h2 k y) x
  rw [divOdometerLim_eq_rounds G σ v x, h]
  exact iSup_congr fun _ => by rw [roundOdometer_const]

end LaplacianGrowth.Digraph.Rounds
