import LaplacianGrowth.Divisible.Toppling
import LaplacianGrowth.Divisible.Thorough
import LaplacianGrowth.Divisible.Procedure
import LaplacianGrowth.Rotor.Recurrence
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Odometer limits of the divisible sandpile, identified with the printed limits

Moved from `LaplacianGrowth/Book/Definitions/DefinitionsDivisible.lean` (the Book theorems `d_def_stabilizable` and
`d_defstab` are `divStabilizes_iff_odometer_limit` and `isStabilizing_iff_limits`; the helper `borel_measurable_iff`
is used by the Book theorem `d_toppling`). These are definitions: there is no printed proof; the proofs below only
unfold the library declarations and identify a supremum with the printed limit.
-/

open Filter Topology MeasureTheory
open scoped ENNReal NNReal

universe u

namespace LaplacianGrowth.Divisible.OdometerLimit

open LaplacianGrowth Digraph

variable {ι : Type*} [SemilatticeSup ι]

/-- A nondecreasing function `f ≥ 0` with `⨆ ofReal f < ∞` tends to the real number `(⨆ ofReal f).toReal`. -/
theorem tendsto_toReal_iSup_ofReal {f : ι → ℝ} (hf : Monotone f) (h0 : ∀ t, 0 ≤ f t)
    (hfin : (⨆ t, ENNReal.ofReal (f t)) ≠ ⊤) : Tendsto f atTop (𝓝 (⨆ t, ENNReal.ofReal (f t)).toReal) := by
  have h := (ENNReal.tendsto_toReal hfin).comp (tendsto_atTop_iSup (ENNReal.ofReal_mono.comp hf))
  refine h.congr fun t => ?_
  simp [Function.comp, ENNReal.toReal_ofReal (h0 t)]

/-- If a nondecreasing `f` tends to `c`, then `⨆ ofReal f = ofReal c`. -/
theorem iSup_ofReal_eq_of_tendsto [Nonempty ι] {f : ι → ℝ} (hf : Monotone f) {c : ℝ} (h : Tendsto f atTop (𝓝 c)) :
    (⨆ t, ENNReal.ofReal (f t)) = ENNReal.ofReal c :=
  tendsto_nhds_unique (tendsto_atTop_iSup (ENNReal.ofReal_mono.comp hf))
    ((ENNReal.continuous_ofReal.tendsto c).comp h)

variable {V : Type*} (G : Digraph V)

/-- If `f_t(w) → a(w)` for every `w`, then `σ(v) + Δf_t(v) → σ(v) + Δa(v)` (`Δ` is a finite sum). -/
theorem tendsto_add_laplacian {α : Type*} {l : Filter α} {f : α → V → ℝ} {a : V → ℝ}
    (h : ∀ w, Tendsto (fun t => f t w) l (𝓝 (a w))) (σ : V → ℝ) (v : V) :
    Tendsto (fun t => σ v + G.laplacian (f t) v) l (𝓝 (σ v + G.laplacian a v)) := by
  unfold Digraph.laplacian
  exact tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => (h _).sub (h _))

/-- Borel measurability on `[0,∞) × V × ℝ^V` (`V` discrete and countable) is measurability in `(t, σ)` for each `v`. -/
theorem borel_measurable_iff [Countable V] (U : ℝ≥0 → V → (V → ℝ) → ℝ) :
    (letI : TopologicalSpace V := ⊥; @Measurable (ℝ≥0 × V × (V → ℝ)) ℝ (borel _) _
      (fun p => U p.1 p.2.1 p.2.2)) ↔
      ∀ v, Measurable fun p : ℝ≥0 × (V → ℝ) => U p.1 v p.2 := by
  letI : TopologicalSpace V := ⊥
  haveI : DiscreteTopology V := ⟨rfl⟩
  letI : MeasurableSpace V := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  have hb : borel (ℝ≥0 × V × (V → ℝ)) = (inferInstance : MeasurableSpace (ℝ≥0 × V × (V → ℝ))) :=
    BorelSpace.measurable_eq.symm
  show @Measurable (ℝ≥0 × V × (V → ℝ)) ℝ (borel _) _ _ ↔ _
  rw [hb]
  constructor
  · intro h v
    exact h.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  · intro h
    have hg : Measurable fun q : V × (ℝ≥0 × (V → ℝ)) => U q.2.1 q.1 q.2.2 :=
      measurable_from_prod_countable_right fun v => h v
    exact hg.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

/-- The configurations and odometers of the recursion of `divisible-foundations.tex` lines 31-40 are the library's
`divConfig` and `divOdometer`. -/
theorem eq_divConfig [DecidableEq V] (σ : V → ℝ) (v : ℕ → V) (σ' : ℕ → V → ℝ) (h0 : σ' 0 = σ)
    (hrec : ∀ k x, σ' (k + 1) x =
      σ' k x + max (σ' k (v k) - 1) 0 / G.deg (v k) * G.laplacian (Pi.single (v k) 1) x) :
    σ' = G.divConfig σ v := by
  funext k
  induction k with
  | zero => exact h0
  | succ k ih =>
    funext x
    rw [hrec, ih]
    rfl

/-- `d.def:stabilizable` (`divisible-foundations.tex` lines 105-111; `Digraph.DivStabilizes`): `σ` stabilizes iff some
thorough toppling sequence has an odometer `u_∞ = lim_k u_k` (lines 72-74) that is finite everywhere. The configurations
`σ_k` (eq. `defsigmak`, lines 32-36) and odometers `u_k` (lines 37-40) are `Digraph.divConfig` and `Digraph.divOdometer`
(`eq_divConfig`); `u_k` is nondecreasing (`Digraph.divOdometer_mono`), so `u_∞` finite is convergence of `u_k(x)`. -/
theorem divStabilizes_iff_odometer_limit :
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ σ : V → ℝ, G.DivStabilizes σ ↔
      ∃ (v : ℕ → V) (σ' : ℕ → V → ℝ) (u : ℕ → V → ℝ),
        (∀ x : V, {k : ℕ | v k = x}.Infinite) ∧
        σ' 0 = σ ∧
        (∀ k x, σ' (k + 1) x =
          σ' k x + max (σ' k (v k) - 1) 0 / G.deg (v k) * G.laplacian (Pi.single (v k) 1) x) ∧
        (∀ k x, u k x =
          ∑ j ∈ Finset.range k, max (σ' j (v j) - 1) 0 / G.deg (v j) * (Pi.single (v j) 1 : V → ℝ) x) ∧
        ∀ x : V, ∃ c : ℝ, Tendsto (fun k => u k x) atTop (𝓝 c) := by
  intro V _ G _ _ _ _ σ
  constructor
  · rintro ⟨v, hv, hfin⟩
    refine ⟨v, G.divConfig σ v, G.divOdometer σ v, hv, rfl, fun k x => rfl, fun k x => ?_, fun x => ?_⟩
    · simp [Digraph.divOdometer, Finset.sum_apply]
    · exact ⟨_, tendsto_toReal_iSup_ofReal (fun a b hab => G.divOdometer_mono σ v hab x)
        (fun k => G.divOdometer_nonneg σ v k x) (hfin x).ne⟩
  · rintro ⟨v, σ', u, hv, h0, hrec, hu, hlim⟩
    have hσ := eq_divConfig G σ v σ' h0 hrec
    have hu' : u = G.divOdometer σ v := by
      funext k x
      rw [hu, hσ]
      simp [Digraph.divOdometer, Finset.sum_apply]
    subst hu'
    refine ⟨v, hv, fun x => ?_⟩
    obtain ⟨c, hc⟩ := hlim x
    rw [Digraph.divOdometerLim,
      iSup_ofReal_eq_of_tendsto (fun a b hab => G.divOdometer_mono σ v hab x) hc]
    exact ENNReal.ofReal_lt_top

/-- `d.defstab` (`chapter-divisible-sandpile.tex` lines 253-257; `Digraph.IsStabilizing`): `U_∞^σ < ∞` everywhere iff
`U_t^σ(v)` converges to a real number (`tendsto_toReal_iSup_ofReal`, `iSup_ofReal_eq_of_tendsto`); then
`σ^U_t(v) = σ(v) + ΔU_t^σ(v) → σ(v) + ΔU_∞^σ(v)` by local finiteness (`tendsto_add_laplacian`, the note of lines
245-251), and `σ^U_∞ ≤ 1` is the library's `σ + ΔU_∞ ≤ 1`. -/
theorem isStabilizing_iff_limits :
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ U : ℝ≥0 → V → (V → ℝ) → ℝ, G.IsTopplingProcedure U → ∀ σ : V → ℝ, G.IsStabilizing U σ ↔
      (∀ v, ∃ c : ℝ, Tendsto (fun t => U t v σ) atTop (𝓝 c)) ∧
      ∀ v, ∃ l : ℝ, l ≤ 1 ∧ Tendsto (fun t => σ v + G.laplacian (fun w => U t w σ) v) atTop (𝓝 l) := by
  intro V _ G _ _ _ _ U hU σ
  constructor
  · rintro ⟨hfin, hle⟩
    have ha : ∀ w, Tendsto (fun t => U t w σ) atTop (𝓝 (procOdometer U σ w).toReal) := fun w =>
      tendsto_toReal_iSup_ofReal (hU.mono w σ) (fun t => hU.nonneg t w σ) (hfin w).ne
    exact ⟨fun v => ⟨_, ha v⟩, fun v => ⟨_, hle v, tendsto_add_laplacian G ha σ v⟩⟩
  · rintro ⟨hc, hl⟩
    choose c hc using hc
    have hodo : ∀ w, procOdometer U σ w = ENNReal.ofReal (c w) := fun w =>
      iSup_ofReal_eq_of_tendsto (hU.mono w σ) (hc w)
    have hc0 : ∀ w, 0 ≤ c w := fun w =>
      ge_of_tendsto (hc w) (Eventually.of_forall fun t => hU.nonneg t w σ)
    have hreal : (fun w => (procOdometer U σ w).toReal) = c := by
      funext w
      rw [hodo, ENNReal.toReal_ofReal (hc0 w)]
    refine ⟨fun w => by rw [hodo]; exact ENNReal.ofReal_lt_top, fun v => ?_⟩
    obtain ⟨l, hl1, hlt⟩ := hl v
    have heq := tendsto_nhds_unique hlt (tendsto_add_laplacian G hc σ v)
    show σ v + G.laplacian (fun w => (procOdometer U σ w).toReal) v ≤ 1
    rw [hreal, ← heq]
    exact hl1

end LaplacianGrowth.Divisible.OdometerLimit
