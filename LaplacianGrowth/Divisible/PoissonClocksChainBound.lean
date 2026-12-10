import LaplacianGrowth.Divisible.PoissonClocksChains
import LaplacianGrowth.Graph.Digraph

/-!
# Poisson clocks (`E.poisson2`): the probability of a chain of rings backwards in time

`chapter-divisible-sandpile.tex` at pin 65beea4, lines 479-488: for `v₀ ∈ V`, `t₀ > 0` and `N ≥ 1`, the event
`A_N(v₀, t₀)` that there are clock rings `t₀ > t_1 > ⋯ > t_N > 0` at vertices `v_1, …, v_N` with `v_j = v_{j-1}` or
`v_j ∼ v_{j-1}` has probability at most `(deg_max + 1)^N t₀^N / N!`, by "a union bound over the possible vertex
sequences" (line 482): there are at most `(deg_max + 1)^N` of them (`card_ringWalks_le`), and each has probability at
most `t₀^N / N!` (`measure_chainEvent_nil_le`).
-/

namespace LaplacianGrowth.PoissonClocks

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u

variable {V : Type u} [DecidableEq V] (G : Digraph V)

/-! ### The possible vertex sequences -/

/-- The vertex `v` and its neighbours. -/
def closedNbhd (v : V) : Finset V := insert v (Finset.univ.image (G.head v))

lemma mem_closedNbhd {v w : V} : w ∈ closedNbhd G v ↔ w = v ∨ G.Adj v w := by
  simp [closedNbhd, Digraph.Adj]

lemma card_closedNbhd_le (v : V) : (closedNbhd G v).card ≤ G.deg v + 1 := by
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact Finset.card_image_le.trans (by simp)

/-- The possible vertex sequences `v_1, …, v_n` from `v₀ = v` (`E.poisson2`, 65beea4 lines 481-482: `v_j = v_{j-1}` or
`v_j ∼ v_{j-1}`), as lists `[v_n, …, v_1]`. -/
def ringWalks : ℕ → V → Finset (List V)
  | 0, _ => {[]}
  | n + 1, v => (closedNbhd G v).biUnion fun v' => (ringWalks n v').image fun l => l ++ [v']

lemma length_of_mem_ringWalks : ∀ (n : ℕ) (v : V) (us : List V), us ∈ ringWalks G n v → us.length = n
  | 0, _, us, h => by
    simp only [ringWalks, Finset.mem_singleton] at h
    simp [h]
  | n + 1, v, us, h => by
    simp only [ringWalks, Finset.mem_biUnion, Finset.mem_image] at h
    obtain ⟨v', _, l, hl, rfl⟩ := h
    simp [length_of_mem_ringWalks n v' l hl]

/-- There are at most `(deg_max + 1)^n` possible vertex sequences (`E.poisson2`, 65beea4 lines 482-485). -/
lemma card_ringWalks_le {D : ℕ} (hD : ∀ v, G.deg v ≤ D) : ∀ (n : ℕ) (v : V), (ringWalks G n v).card ≤ (D + 1) ^ n
  | 0, _ => by simp [ringWalks]
  | n + 1, v => by
    calc (ringWalks G (n + 1) v).card
        ≤ ∑ v' ∈ closedNbhd G v, ((ringWalks G n v').image fun l => l ++ [v']).card := by
          rw [ringWalks]
          exact Finset.card_biUnion_le
      _ ≤ ∑ v' ∈ closedNbhd G v, (D + 1) ^ n :=
          Finset.sum_le_sum fun v' _ => Finset.card_image_le.trans (card_ringWalks_le hD n v')
      _ = (closedNbhd G v).card * (D + 1) ^ n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (D + 1) * (D + 1) ^ n :=
          Nat.mul_le_mul_right _ ((card_closedNbhd_le G v).trans (Nat.add_le_add_right (hD v) 1))
      _ = (D + 1) ^ (n + 1) := by ring

lemma reverse_ofFn_mem_ringWalks : ∀ (n : ℕ) (w : Fin (n + 1) → V),
    (∀ j : Fin n, w j.succ = w j.castSucc ∨ G.Adj (w j.castSucc) (w j.succ)) →
    (List.ofFn fun j : Fin n => w j.succ).reverse ∈ ringWalks G n (w 0)
  | 0, w, _ => by simp [ringWalks]
  | n + 1, w, h => by
    rw [List.ofFn_succ, List.reverse_cons, ringWalks]
    refine Finset.mem_biUnion.2 ⟨w (0 : Fin (n + 1)).succ, (mem_closedNbhd G).2 (h 0),
      Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩
    exact reverse_ofFn_mem_ringWalks n (fun i => w i.succ) fun j => h j.succ

/-! ### Chains of rings from the rings of the event -/

omit [DecidableEq V] in
lemma isRingChain_ofFn {ω : V × ℕ → ℝ} :
    ∀ (N : ℕ) (w : Fin (N + 1) → V) (τ : Fin (N + 1) → ℝ) (k : Fin N → ℕ),
      StrictAnti τ → 0 < τ (Fin.last N) → (∀ j : Fin N, τ j.succ = ringTime ω (w j.succ) (k j)) →
      IsRingChain ω (List.ofFn fun j : Fin N => (w j.succ, k j)) ∧
        chainTop ω (List.ofFn fun j : Fin N => (w j.succ, k j)) < τ 0
  | 0, w, τ, k, _, h0, _ => by
    rw [List.ofFn_zero]
    exact ⟨trivial, h0⟩
  | N + 1, w, τ, k, hτ, h0, hk => by
    have ih := isRingChain_ofFn N (fun i => w i.succ) (fun i => τ i.succ) (fun i => k i.succ)
      (hτ.comp_strictMono (Fin.strictMono_succ)) h0 (fun j => hk j.succ)
    have h2 : chainTop ω _ < τ (0 : Fin (N + 1)).succ := ih.2
    rw [hk 0] at h2
    rw [List.ofFn_succ]
    refine ⟨⟨h2, ih.1⟩, ?_⟩
    show ringTime ω (w (0 : Fin (N + 1)).succ) (k 0) < τ 0
    rw [← hk 0]
    exact hτ (Fin.succ_pos 0)

omit [DecidableEq V] in
lemma mem_chainEvent {ω : V × ℕ → ℝ} {t₀ : ℝ} : ∀ (d c : List (V × ℕ)),
    IsRingChain ω (d.reverse ++ c) → chainTop ω (d.reverse ++ c) < t₀ → ω ∈ chainEvent t₀ (d.map Prod.fst) c
  | [], c, h1, h2 => by simpa [chainEvent] using And.intro h1 h2
  | e :: d, c, h1, h2 => by
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h1 h2
    simp only [List.map_cons, chainEvent, mem_iUnion]
    exact ⟨e.2, mem_chainEvent d (e :: c) h1 h2⟩

/-! ### The union bound -/

/-- `E.poisson2`, the display of 65beea4 lines 483-488: `P{A_N(v₀, t₀)} ≤ (deg_max + 1)^N t₀^N / N!`, by a union
bound over the possible vertex sequences (line 482). The event is that of lines 479-482, with the ring times
`t_k^v = ringTime ω v k`; the bound is for its outer measure. -/
theorem measure_backward_chain_le {D : ℕ} (hD : ∀ v, G.deg v ≤ D) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = expMeasure 1) (v₀ : V) {t₀ : ℝ} (ht₀ : 0 < t₀) (N : ℕ) :
    iidLaw (V × ℕ) ν {ω | ∃ (w : Fin (N + 1) → V) (τ : Fin (N + 1) → ℝ), w 0 = v₀ ∧ τ 0 = t₀ ∧ StrictAnti τ ∧
        0 < τ (Fin.last N) ∧ ∀ j : Fin N, (∃ k : ℕ, 1 ≤ k ∧ τ j.succ = ringTime ω (w j.succ) k) ∧
          (w j.succ = w j.castSucc ∨ G.Adj (w j.castSucc) (w j.succ))} ≤
      ENNReal.ofReal (((D : ℝ) + 1) ^ N * t₀ ^ N / (N.factorial : ℝ)) := by
  refine (measure_mono (t := ⋃ us ∈ ringWalks G N v₀, chainEvent t₀ us []) ?_).trans
    ((measure_biUnion_finset_le _ _).trans ?_)
  · rintro ω ⟨w, τ, hw0, hτ0, hτ, hlast, hj⟩
    choose k hk using fun j => (hj j).1
    have hc := isRingChain_ofFn (ω := ω) N w τ k hτ hlast fun j => (hk j).2
    have hmem := mem_chainEvent (ω := ω) (t₀ := t₀) (List.ofFn fun j : Fin N => (w j.succ, k j)).reverse []
      (by simpa using hc.1) (by simpa [hτ0] using hc.2)
    have hus : ((List.ofFn fun j : Fin N => (w j.succ, k j)).reverse.map Prod.fst) =
        (List.ofFn fun j : Fin N => w j.succ).reverse := by
      rw [List.map_reverse, List.map_ofFn]
      rfl
    rw [hus] at hmem
    refine mem_iUnion₂.2 ⟨_, ?_, hmem⟩
    rw [← hw0]
    exact reverse_ofFn_mem_ringWalks G N w fun j => (hj j).2
  · calc ∑ us ∈ ringWalks G N v₀, iidLaw (V × ℕ) ν (chainEvent t₀ us [])
        ≤ ∑ us ∈ ringWalks G N v₀, ENNReal.ofReal (t₀ ^ N / (N.factorial : ℝ)) :=
          Finset.sum_le_sum fun us hus => by
            have h := measure_chainEvent_nil_le ν hν ht₀ us
            rwa [length_of_mem_ringWalks G N v₀ us hus] at h
      _ = ((ringWalks G N v₀).card : ℝ≥0∞) * ENNReal.ofReal (t₀ ^ N / (N.factorial : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (((D : ℝ) + 1) ^ N) * ENNReal.ofReal (t₀ ^ N / (N.factorial : ℝ)) := by
          gcongr
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (by exact_mod_cast card_ringWalks_le G hD N v₀)
      _ = ENNReal.ofReal (((D : ℝ) + 1) ^ N * t₀ ^ N / (N.factorial : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_div_assoc]

end LaplacianGrowth.PoissonClocks
