import LaplacianGrowth.Rotor.ExercisesRangeSharpCount
import LaplacianGrowth.Rotor.Range

/-!
# Circuit lengths, circuit ranges and the range of the walk for the diamond configuration

The solution of `x.rotor-range-sharp` (`chapter-solutions.tex` at `65beea4`): the range of the `n`th circuit is
`B(0, n)` (lines 5180-5181); the `n`th circuit has length `2 (4 (n-1)^2 + 8 (n-1) + 4) = 8 n^2` (lines 5183-5189); hence
`T(n) = 8 ∑_{j ≤ n} j^2 = 4n(n+1)(2n+1)/3` and `#R_{T(n)} = #B(0, n) = 2n^2 + 2n + 1` (lines 5190-5195).
-/

namespace LaplacianGrowth.ExercisesRangeSharp

open Digraph

/-- The directed edges with an endpoint in `B(0, r)`. -/
def incident (r : ℤ) : Set ((u : Fin 2 → ℤ) × Fin (squareClockwise.deg u)) :=
  {p | p.1 ∈ diamond r ∨ squareClockwise.head p.1 p.2 ∈ diamond r}

/-- During the `n`th circuit the walk only traverses edges incident to `S_n` (from `circuit_edges`). -/
theorem edge_mem {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (h0 : squareClockwise.circuitTime rho0 0 (n - 1) ≤ r)
    (h1 : (r : ℕ∞) < squareClockwise.circuitTime rho0 0 n) : squareClockwise.rotorEdge rho0 0 r ∈ incident ((n : ℤ) - 1) := by
  classical
  have h := (circuit_edges n hn).2 (squareClockwise.rotorEdge rho0 0 r)
  by_contra hc
  have hc' : ¬ ((squareClockwise.rotorEdge rho0 0 r).1 ∈ S n ∨
      squareClockwise.head (squareClockwise.rotorEdge rho0 0 r).1 (squareClockwise.rotorEdge rho0 0 r).2 ∈ S n) := hc
  rw [if_neg hc'] at h
  have hmem : r ∈ {r' : ℕ | squareClockwise.circuitTime rho0 0 (n - 1) ≤ r' ∧
      (r' : ℕ∞) < squareClockwise.circuitTime rho0 0 n ∧
      squareClockwise.rotorEdge rho0 0 r' = squareClockwise.rotorEdge rho0 0 r} := ⟨h0, h1, rfl⟩
  exact Set.encard_ne_zero_of_mem hmem h

/-- During the `n`th circuit the walk traverses every edge incident to `S_n` (from `circuit_edges`). -/
theorem exists_time {n : ℕ} (hn : 1 ≤ n) {p : (u : Fin 2 → ℤ) × Fin (squareClockwise.deg u)}
    (hp : p ∈ incident ((n : ℤ) - 1)) : ∃ r : ℕ, squareClockwise.circuitTime rho0 0 (n - 1) ≤ r ∧
      (r : ℕ∞) < squareClockwise.circuitTime rho0 0 n ∧ squareClockwise.rotorEdge rho0 0 r = p := by
  classical
  have h := (circuit_edges n hn).2 p
  have hp' : p.1 ∈ S n ∨ squareClockwise.head p.1 p.2 ∈ S n := hp
  rw [if_pos hp'] at h
  have hne : {r : ℕ | squareClockwise.circuitTime rho0 0 (n - 1) ≤ r ∧
      (r : ℕ∞) < squareClockwise.circuitTime rho0 0 n ∧ squareClockwise.rotorEdge rho0 0 r = p}.encard ≠ 0 := by
    rw [h]
    exact one_ne_zero
  exact Set.nonempty_of_encard_ne_zero hne

/-- During the `n`th circuit the walk traverses every edge at most once (from `circuit_edges`). -/
theorem time_inj {n : ℕ} (hn : 1 ≤ n) {a b : ℕ} (ha0 : squareClockwise.circuitTime rho0 0 (n - 1) ≤ a)
    (ha1 : (a : ℕ∞) < squareClockwise.circuitTime rho0 0 n) (hb0 : squareClockwise.circuitTime rho0 0 (n - 1) ≤ b)
    (hb1 : (b : ℕ∞) < squareClockwise.circuitTime rho0 0 n)
    (hab : squareClockwise.rotorEdge rho0 0 a = squareClockwise.rotorEdge rho0 0 b) : a = b := by
  classical
  have h := (circuit_edges n hn).2 (squareClockwise.rotorEdge rho0 0 a)
  have hle : {r : ℕ | squareClockwise.circuitTime rho0 0 (n - 1) ≤ r ∧ (r : ℕ∞) < squareClockwise.circuitTime rho0 0 n ∧
      squareClockwise.rotorEdge rho0 0 r = squareClockwise.rotorEdge rho0 0 a}.encard ≤ 1 := by
    rw [h]
    split_ifs <;> simp
  exact Set.encard_le_one_iff.1 hle a b ⟨ha0, ha1, rfl⟩ ⟨hb0, hb1, hab.symm⟩

/-- `chapter-solutions.tex` lines 5183-5187: the length of the `n`th circuit is the number of directed edges incident to
`S_n` (each is traversed exactly once). -/
theorem length_eq {n : ℕ} (hn : 1 ≤ n) {t0 t1 : ℕ} (h0 : squareClockwise.circuitTime rho0 0 (n - 1) = t0)
    (h1 : squareClockwise.circuitTime rho0 0 n = t1) : (((t1 - t0 : ℕ)) : ℕ∞) = (incident ((n : ℤ) - 1)).encard := by
  set I : Set ℕ := {r | t0 ≤ r ∧ r < t1}
  have hI : I.encard = ((t1 - t0 : ℕ) : ℕ∞) := by
    have : I = ↑(Finset.Ico t0 t1) := by
      ext r
      simp [I]
    rw [this, Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico]
  have hmem : ∀ r, r ∈ I ↔ squareClockwise.circuitTime rho0 0 (n - 1) ≤ r ∧
      (r : ℕ∞) < squareClockwise.circuitTime rho0 0 n := fun r => by
    rw [h0, h1]
    simp [I]
  have hinj : Set.InjOn (squareClockwise.rotorEdge rho0 0) I := fun a ha b hb hab =>
    time_inj hn ((hmem a).1 ha).1 ((hmem a).1 ha).2 ((hmem b).1 hb).1 ((hmem b).1 hb).2 hab
  have himg : squareClockwise.rotorEdge rho0 0 '' I = incident ((n : ℤ) - 1) := by
    ext p
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact edge_mem hn ((hmem a).1 ha).1 ((hmem a).1 ha).2
    · intro hp
      obtain ⟨a, ha0, ha1, rfl⟩ := exists_time hn hp
      exact ⟨a, (hmem a).2 ⟨ha0, ha1⟩, rfl⟩
  rw [← himg, hinj.encard_image, hI]

/-- A vertex with a neighbor in `B(0, r)` lies in `B(0, r + 1)`. -/
theorem nrm_le_of_head (u : Fin 2 → ℤ) (k : Fin 4) : nrm u ≤ nrm (squareClockwise.head u k) + 1 := by
  rw [nrm_eq, nrm_eq, head_zero, head_one]
  fin_cases k <;> simp <;> omega

/-- For each direction `k`, the vertices `u` with `u ∈ B(0, r)` or `u + e_k ∈ B(0, r)`: the edges with both endpoints
in `B(0, r)`, the edges leaving it and the edges entering it, `2r^2 + (2r + 1) + (2r + 1)`. -/
theorem card_dir (k : Fin 4) (r : ℕ) :
    ((dfin ((r : ℤ) + 1)).filter (fun u => nrm u ≤ r ∨ nrm (squareClockwise.head u k) ≤ r)).card =
      2 * r ^ 2 + (2 * r + 1) + (2 * r + 1) := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (dfin ((r : ℤ) + 1)).filter (fun u => nrm u ≤ r ∨ nrm (squareClockwise.head u k) ≤ r)) (fun u => nrm u ≤ r)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hA : (dfin ((r : ℤ) + 1)).filter (fun u => (nrm u ≤ r ∨ nrm (squareClockwise.head u k) ≤ r) ∧ nrm u ≤ r) =
      dfin r := by
    ext u
    simp only [Finset.mem_filter, mem_dfin]
    omega
  have hB : (dfin ((r : ℤ) + 1)).filter (fun u => (nrm u ≤ r ∨ nrm (squareClockwise.head u k) ≤ r) ∧ ¬ nrm u ≤ r) =
      (dfin ((r : ℤ) + 1)).filter (fun u => ¬ nrm u ≤ r ∧ nrm (squareClockwise.head u k) ≤ r) := by
    refine Finset.filter_congr fun u _ => ?_
    omega
  rw [hA, hB, card_in] at hsplit
  have hD := Finset.card_filter_add_card_filter_not (s := dfin r) (fun u => nrm (squareClockwise.head u k) ≤ r)
  rw [card_both, card_out] at hD
  omega

/-- `chapter-solutions.tex` lines 5183-5187: `2 (4r^2 + 8r + 4)` directed edges have an endpoint in `B(0, r)`: twice the
`4r^2` internal and `8r + 4` boundary undirected edges (`card_both`, `card_out`, `card_in`; FILL). -/
theorem incident_encard (r : ℕ) : (incident r).encard = ((2 * (4 * r ^ 2 + (8 * r + 4)) : ℕ) : ℕ∞) := by
  classical
  let g : ((u : Fin 2 → ℤ) × Fin (squareClockwise.deg u)) → Fin 4 × (Fin 2 → ℤ) := fun p => (p.2, p.1)
  have hg : Set.InjOn g (incident r) := by
    rintro ⟨u, i⟩ - ⟨v, j⟩ - h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    exact Sigma.ext rfl (heq_of_eq h1)
  let E : Finset (Fin 4 × (Fin 2 → ℤ)) := (Finset.univ ×ˢ dfin ((r : ℤ) + 1)).filter
    (fun q => nrm q.2 ≤ r ∨ nrm (squareClockwise.head q.2 q.1) ≤ r)
  have himg : g '' incident r = ↑E := by
    ext ⟨k, u⟩
    simp only [Set.mem_image, Finset.coe_filter, Finset.mem_product, Finset.mem_univ, true_and, mem_dfin,
      Set.mem_setOf_eq, E]
    constructor
    · rintro ⟨⟨v, i⟩, hp, h⟩
      simp only [g, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := nrm_le_of_head v i
      simp only [incident, diamond, Set.mem_setOf_eq] at hp
      constructor <;> omega
    · rintro ⟨-, h⟩
      exact ⟨⟨u, k⟩, h, rfl⟩
  rw [← hg.encard_image, himg, Set.encard_coe_eq_coe_finsetCard]
  congr 1
  rw [Finset.card_filter, Finset.sum_product, Fin.sum_univ_four]
  simp only [← Finset.card_filter, card_dir]
  ring

/-- `T(n)` as a natural number (it is finite by `circuit_edges`). -/
noncomputable def tt (n : ℕ) : ℕ := (squareClockwise.circuitTime rho0 0 n).toNat

theorem tt_spec (n : ℕ) : squareClockwise.circuitTime rho0 0 n = tt n := by
  rcases n with _ | n
  · simp [tt, circuitTime_zero]
  · exact (ENat.coe_toNat (circuit_edges (n + 1) (by omega)).1.ne).symm

theorem tt_zero : tt 0 = 0 := by
  simp [tt, circuitTime_zero]

/-- `chapter-solutions.tex` lines 5185-5189: the `(n+1)`st circuit has length `2 (4n^2 + 8n + 4) = 8 (n+1)^2`. -/
theorem tt_succ (n : ℕ) : tt (n + 1) = tt n + 8 * (n + 1) ^ 2 := by
  have hle : tt n ≤ tt (n + 1) := by
    have := squareClockwise.circuitTime_mono rho0 0 (Nat.le_succ n)
    rw [tt_spec, tt_spec] at this
    exact_mod_cast this
  have h := length_eq (n := n + 1) (by omega) (t0 := tt n) (t1 := tt (n + 1)) (by simpa using tt_spec n) (tt_spec _)
  have hr : ((n + 1 : ℕ) : ℤ) - 1 = ((n : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hr, incident_encard] at h
  have h' : tt (n + 1) - tt n = 2 * (4 * n ^ 2 + (8 * n + 4)) := by exact_mod_cast h
  have h8 : 2 * (4 * n ^ 2 + (8 * n + 4)) = 8 * (n + 1) ^ 2 := by ring
  rw [h8] at h'
  rw [(Nat.sub_eq_iff_eq_add hle).1 h', add_comm]

/-- `chapter-solutions.tex` lines 5190-5193: `T(n) = 8 ∑_{j=1}^n j^2 = 4n(n+1)(2n+1)/3`. -/
theorem three_tt (n : ℕ) : 3 * tt n = 4 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp [tt_zero]
  | succ n ih =>
    rw [tt_succ, mul_add, ih]
    ring

theorem walk_tt (n : ℕ) : squareClockwise.rotorWalk rho0 0 (tt n) = 0 :=
  (squareClockwise.isCircuitEnd_of_circuitTime_eq rho0 0 n (tt n) (tt_spec n)).1.1

/-- `chapter-solutions.tex` lines 5180-5181: the range of the `n`th circuit is `B(0, n)`: the tails of the edges incident
to `B(0, n - 1)`, and the end point `0`. -/
theorem circuitRange_eq {n : ℕ} (hn : 1 ≤ n) : squareClockwise.circuitRange rho0 0 n = diamond n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hS : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by
    push_cast
    ring
  ext x
  simp only [circuitRange, Set.mem_setOf_eq]
  constructor
  · rintro ⟨r, h0, h1, rfl⟩
    rw [tt_spec] at h1
    rcases (Nat.cast_le.1 h1 : r ≤ tt (m + 1)).lt_or_eq with hlt | rfl
    · have he := edge_mem (n := m + 1) (by omega) (r := r) (by simpa using h0) (by rw [tt_spec]; exact_mod_cast hlt)
      rw [hS] at he
      have := nrm_le_of_head (squareClockwise.rotorEdge rho0 0 r).1 (squareClockwise.rotorEdge rho0 0 r).2
      simp only [incident, diamond, Set.mem_setOf_eq] at he
      show nrm (squareClockwise.rotorEdge rho0 0 r).1 ≤ _
      push_cast
      omega
    · rw [walk_tt]
      show nrm 0 ≤ _
      simp only [nrm, Pi.zero_apply, abs_zero, add_zero]
      positivity
  · intro hx
    have hk : ∃ k : Fin 4, (⟨x, k⟩ : (u : Fin 2 → ℤ) × Fin (squareClockwise.deg u)) ∈ incident m := by
      by_cases h : nrm x ≤ m
      · exact ⟨0, Or.inl h⟩
      · have hx' : nrm x = (m : ℤ) + 1 := by
          simp only [diamond, Set.mem_setOf_eq] at hx
          push_cast at hx
          omega
        obtain ⟨-, y, hy, hxy⟩ := mem_outerBoundary (by positivity) hx'
        obtain ⟨k, hk⟩ := (SquareTrap.sc_symmetric y x).1 hxy
        exact ⟨k, Or.inr (by rw [hk]; exact hy)⟩
    obtain ⟨k, hk⟩ := hk
    rw [← hS] at hk
    obtain ⟨r, h0, h1, he⟩ := exists_time (n := m + 1) (by omega) hk
    exact ⟨r, by simpa using h0, h1.le, congrArg Sigma.fst he⟩

/-- `chapter-solutions.tex` line 5195: `R_{T(n)} = B(0, n)`: the range up to `T(n)` is the union of the ranges of the
first `n` circuits (FILL: the solution leaves this union implicit). -/
theorem range_eq {n : ℕ} (hn : 1 ≤ n) : squareClockwise.rotorRange rho0 0 (tt n) = diamond n := by
  ext x
  simp only [rotorRange, Set.mem_setOf_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hex : ∃ m, s ≤ tt m := ⟨n, hs⟩
    have hms : s ≤ tt (Nat.find hex) := Nat.find_spec hex
    have hmn : Nat.find hex ≤ n := Nat.find_min' hex hs
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, tt_zero, Nat.le_zero] at hms
      rw [hms]
      show nrm 0 ≤ _
      simp [nrm]
    · have hlt : ¬ s ≤ tt (Nat.find hex - 1) := Nat.find_min hex (by omega)
      have hx : squareClockwise.rotorWalk rho0 0 s ∈ squareClockwise.circuitRange rho0 0 (Nat.find hex) := by
        obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
        rw [hj] at hms hlt ⊢
        refine ⟨s, ?_, ?_, rfl⟩
        · rw [tt_spec]
          exact_mod_cast (by simpa using hlt : tt j < s).le
        · rw [tt_spec]
          exact_mod_cast hms
      rw [circuitRange_eq hpos] at hx
      simp only [diamond, Set.mem_setOf_eq] at hx ⊢
      have : (Nat.find hex : ℤ) ≤ n := by exact_mod_cast hmn
      omega
  · intro hx
    rw [← circuitRange_eq hn] at hx
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨r, -, h1, rfl⟩ := hx
    rw [tt_spec] at h1
    exact ⟨r, by exact_mod_cast h1, rfl⟩

/-- `chapter-solutions.tex` line 5195: `#R_{T(n)} = #B(0, n) = 2n^2 + 2n + 1`. -/
theorem range_ncard {n : ℕ} (hn : 1 ≤ n) : (squareClockwise.rotorRange rho0 0 (tt n)).ncard = 2 * n ^ 2 + 2 * n + 1 := by
  rw [range_eq hn, diamond_eq, Set.ncard_coe_finset]
  exact_mod_cast card_dfin n

end LaplacianGrowth.ExercisesRangeSharp
