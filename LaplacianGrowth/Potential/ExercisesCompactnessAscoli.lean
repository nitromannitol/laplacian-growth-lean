import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.OrderClosed

/-!
# `x.harmonic-compactness`, third step: Arzelà–Ascoli with a diagonal argument (`chapter-solutions.tex`, pin `65beea4`)

Solution of `x.harmonic-compactness`, lines 2534-2536: "by the Arzelà–Ascoli theorem with a diagonal argument there is
a subsequence converging uniformly on compact sets to a continuous `h`".

* `subseq_on_compact`: on a compact set, functions with a common Lipschitz constant and a common bound have a uniformly
  convergent subsequence (Mathlib's `BoundedContinuousFunction.arzela_ascoli`);
* `exists_exhaustion`: an open set of a proper metric space is the union of compact sets `E_0 ⊆ E_1 ⊆ ⋯` such that
  each compact subset lies in one `E_m` (Mathlib's `CompactExhaustion`, on the open set);
* `diag_subseq`: the diagonal argument along `E_0, E_1, …`.
-/

open Filter Topology Set Metric

namespace LaplacianGrowth.CompactnessAscoli

variable {X : Type*} [MetricSpace X]

/-- Arzelà–Ascoli on a compact set `K`: if `|g_n(x) - g_n(y)| ≤ C|x - y|` and `|g_n| ≤ M` on `K`, a subsequence
converges uniformly on `K`. -/
theorem subseq_on_compact {K : Set X} (hK : IsCompact K) (g : ℕ → X → ℝ) {C M : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ n, ∀ x ∈ K, ∀ y ∈ K, |g n x - g n y| ≤ C * dist x y) (hb : ∀ n, ∀ x ∈ K, |g n x| ≤ M) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : X → ℝ, TendstoUniformlyOn (fun k => g (ψ k)) v atTop K := by
  classical
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hcont : ∀ n, Continuous fun x : K => g n x := fun n =>
    (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y => by
      rw [Real.coe_toNNReal _ hC, Real.dist_eq, Subtype.dist_eq]
      exact hlip n x x.2 y y.2).continuous
  let F : ℕ → BoundedContinuousFunction K ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x : K => g n x, hcont n⟩
  have hblim : Tendsto (fun t : ℝ => C * t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul C
  have hA := BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc (Set.range F)
    (by
      rintro f x ⟨n, rfl⟩
      exact abs_le.1 (hb n x x.2))
    (Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => C * t) hblim _ (by
      rintro x y ⟨_, n, rfl⟩
      show dist (g n x) (g n y) ≤ C * dist x y
      rw [Real.dist_eq, Subtype.dist_eq]
      exact hlip n x x.2 y y.2))
  obtain ⟨a, -, ψ, hψ, hlim⟩ := hA.isSeqCompact fun n => subset_closure (mem_range_self (f := F) n)
  refine ⟨ψ, hψ, fun x => if h : x ∈ K then a ⟨x, h⟩ else 0, ?_⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have h2 : ((fun x => if h : x ∈ K then a ⟨x, h⟩ else 0) ∘ (↑) : K → ℝ) = ⇑a := by
    ext ⟨x, hx⟩
    simp [hx]
  rw [h2]
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hlim

/-- `subseq_on_compact` for the functions of index `n ≥ N`. -/
theorem subseq_on_compact' {K : Set X} (hK : IsCompact K) (g : ℕ → X → ℝ) {C M : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (hlip : ∀ n, N ≤ n → ∀ x ∈ K, ∀ y ∈ K, |g n x - g n y| ≤ C * dist x y)
    (hb : ∀ n, N ≤ n → ∀ x ∈ K, |g n x| ≤ M) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : X → ℝ, TendstoUniformlyOn (fun k => g (ψ k)) v atTop K := by
  obtain ⟨ψ, hψ, v, hv⟩ := subseq_on_compact hK (fun n => g (n + N)) hC (fun n => hlip _ (by omega))
    (fun n => hb _ (by omega))
  exact ⟨fun k => ψ k + N, fun a b hab => by simpa using hψ hab, v, hv⟩

/-- An open set `Ω` of a proper metric space is the union of compact sets `E_m ⊆ Ω` such that every compact subset of
`Ω` lies in one of them. -/
theorem exists_exhaustion [ProperSpace X] {Ω : Set X} (hΩ : IsOpen Ω) :
    ∃ E : ℕ → Set X, (∀ m, IsCompact (E m) ∧ E m ⊆ Ω) ∧ ∀ K ⊆ Ω, IsCompact K → ∃ m, K ⊆ E m := by
  haveI := hΩ.locallyCompactSpace
  let C := CompactExhaustion.choice Ω
  refine ⟨fun m => Subtype.val '' C m, fun m => ⟨(C.isCompact m).image continuous_subtype_val, ?_⟩, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · intro K hKΩ hK
    have hs : IsCompact (Subtype.val ⁻¹' K : Set Ω) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKΩ]
      exact hK
    obtain ⟨m, hm⟩ := C.exists_superset_of_isCompact hs
    exact ⟨m, fun x hx => ⟨⟨x, hKΩ hx⟩, hm hx, rfl⟩⟩

/-- The diagonal argument: if on each `E_m` the functions `g_n` (`n ≥ N_m`) have a common Lipschitz constant and a
common bound, one subsequence converges uniformly on every `E_m`. -/
theorem diag_subseq (E : ℕ → Set X) (hE : ∀ m, IsCompact (E m)) (g : ℕ → X → ℝ)
    (hg : ∀ m, ∃ N : ℕ, ∃ C M : ℝ, 0 ≤ C ∧ ∀ n, N ≤ n →
      (∀ x ∈ E m, ∀ y ∈ E m, |g n x - g n y| ≤ C * dist x y) ∧ ∀ x ∈ E m, |g n x| ≤ M) :
    ∃ D : ℕ → ℕ, StrictMono D ∧ ∃ u : X → ℝ, ∀ m, TendstoUniformlyOn (fun k => g (D k)) u atTop (E m) := by
  have step : ∀ (φ : ℕ → ℕ) (m : ℕ), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((∀ n, n ≤ φ n) → ∃ v : X → ℝ, TendstoUniformlyOn (fun k => g (φ (ψ k))) v atTop (E m)) := by
    intro φ m
    by_cases hφ : ∀ n, n ≤ φ n
    · obtain ⟨N, C, M, hC, h⟩ := hg m
      obtain ⟨ψ, hψ, v, hv⟩ := subseq_on_compact' (hE m) (fun n => g (φ n)) hC N
        (fun n hn => (h _ (hn.trans (hφ n))).1) (fun n hn => (h _ (hn.trans (hφ n))).2)
      exact ⟨ψ, hψ, fun _ => ⟨v, hv⟩⟩
    · exact ⟨id, strictMono_id, fun h => absurd h hφ⟩
  choose ψ hψ hv using step
  let Φ : ℕ → ℕ → ℕ := fun m => Nat.rec (motive := fun _ => ℕ → ℕ) id (fun m φ => φ ∘ ψ φ m) m
  have hmono : ∀ m, StrictMono (Φ m) := by
    intro m
    induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hψ (Φ m) m)
  have hle : ∀ m n, n ≤ Φ m n := fun m n => (hmono m).id_le n
  have hconv : ∀ m, ∃ v : X → ℝ, TendstoUniformlyOn (fun k => g (Φ (m + 1) k)) v atTop (E m) :=
    fun m => hv (Φ m) m (hle m)
  have hfac : ∀ i j, i ≤ j → ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ k, Φ j k = Φ i (τ k) := by
    intro i j hij
    induction hij with
    | refl => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | step _ ih =>
      obtain ⟨τ, hτ, he⟩ := ih
      exact ⟨τ ∘ ψ (Φ _) _, hτ.comp (hψ _ _), fun k => he _⟩
  choose v hvm using hconv
  let D : ℕ → ℕ := fun k => Φ (k + 1) k
  have hD : StrictMono D := strictMono_nat_of_lt_succ fun k => by
    show Φ (k + 1) k < Φ (k + 1) (ψ (Φ (k + 1)) (k + 1) (k + 1))
    exact hmono (k + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) ((hψ _ _).id_le _))
  have hDm : ∀ m, TendstoUniformlyOn (fun k => g (D k)) (v m) atTop (E m) := by
    intro m
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hvm m) ε hε)
    refine eventually_atTop.2 ⟨max N m, fun k hk => ?_⟩
    obtain ⟨τ, hτ, he⟩ := hfac (m + 1) (k + 1) (by omega)
    have hk' : D k = Φ (m + 1) (τ k) := he k
    rw [hk']
    exact hN (τ k) ((le_max_left _ _).trans (hk.trans (hτ.id_le k)))
  refine ⟨D, hD, fun x => limUnder atTop fun k => g (D k) x, fun m => (hDm m).congr_right fun x hx => ?_⟩
  exact (((hDm m).tendsto_at hx).limUnder_eq).symm

end LaplacianGrowth.CompactnessAscoli
