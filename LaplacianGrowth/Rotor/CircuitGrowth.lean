import LaplacianGrowth.Rotor.CircuitRotorPath
import LaplacianGrowth.Rotor.CircuitRotorPaths

/-!
# Every circuit, incomplete first circuits, and circuit growth

`chapter-rotor-basic.tex`, lines 872-973: `l.circuit-visit-upper` for every circuit (restart at `T(n-1)`),
`l.incomplete-circuit` (from `l.circuit-rotor-path`), and `l.circuit-growth` (restart at `T(n)`: the rotors on `A_n` lead
to `o`).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `l.circuit-visit-upper` (line 872): every circuit, complete or incomplete, has at most `deg x` departures from `x`. -/
theorem circuitDepartures_le (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (n : ℕ) (hn : 1 ≤ n) (x : V) : G.circuitDepartures ρ o n x ≤ G.deg x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases htop : G.circuitTime ρ o m = ⊤
  · -- no time `r` satisfies `⊤ ≤ r`: the walk has no departures in this circuit
    have hempty : G.circuitDepartures ρ o (m + 1) x = 0 := by
      unfold circuitDepartures
      have hset : {r : ℕ | G.circuitTime ρ o (m + 1 - 1) ≤ r ∧ (r : ℕ∞) < G.circuitTime ρ o (m + 1) ∧
          G.rotorWalk ρ o r = x} = ∅ := by
        ext r
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, _, _⟩
        rw [Nat.add_sub_cancel, htop] at h1
        exact ENat.coe_ne_top r (top_le_iff.mp h1)
      rw [hset, Set.encard_empty]
    rw [hempty]
    exact zero_le
  · -- `T(m) = t` is finite: the `(m+1)`st circuit is the first circuit of the walk restarted at `t`
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp htop
    rw [G.circuitDepartures_succ ρ o hdeg m t ht.symm x]
    exact G.circuitDepartures_one_le hE (G.rotorAt ρ o t) o hdeg x

/-- `l.incomplete-circuit` (line 924). -/
theorem circuitTime_one_eq_top_of_chain (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (x : ℕ → V)
    (hinj : Function.Injective x) (hdeg : 1 ≤ G.deg (x 0)) (hchain : ∀ k, G.rotorNext ρ (x (k + 1)) = x k) :
    G.circuitTime ρ (x 0) 1 = ⊤ := by
  by_contra hne
  have hT : G.circuitTime ρ (x 0) 1 < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hne
  -- for every `k`, following the rotors from `x k` reaches `x 0`
  have claim : ∀ k, (G.rotorNext ρ)^[k] (x k) = x 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, hchain k, ih]
  -- so each `x (k+1)` is departed during the first circuit, at a time `r < t`
  let S : Finset V := (Finset.range t).image (fun r => G.rotorWalk ρ (x 0) r)
  have hmem : ∀ k : ℕ, x (k + 1) ∈ (S : Set V) := by
    intro k
    have hpos : 0 < G.deg (x (k + 1)) := Fin.pos (ρ ⟨x (k + 1), by simp⟩)
    have hd := circuitDepartures_one_eq_of_rotorPath G hE ρ (x 0) hdeg hT (x (k + 1)) ⟨k + 1, claim (k + 1)⟩
    have hne0 : G.circuitDepartures ρ (x 0) 1 (x (k + 1)) ≠ 0 := by
      rw [hd]
      exact_mod_cast hpos.ne'
    unfold circuitDepartures at hne0
    obtain ⟨r, _, hrt, hrw⟩ := Set.nonempty_of_encard_ne_zero hne0
    rw [← ht] at hrt
    have hrt' : r < t := by exact_mod_cast hrt
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨r, Finset.mem_range.2 hrt', hrw⟩)
  have hf : Function.Injective (fun k : ℕ => x (k + 1)) := fun a b hab => by
    have h := hinj hab
    omega
  have hinf : (S : Set V).Infinite := Set.infinite_of_injective_forall_mem hf hmem
  exact hinf (Finset.finite_toSet S)

/-- `l.circuit-growth` (ii) (line 948): a complete `(n+1)`st circuit has exactly `deg x` departures from each `x ∈ A_n`. -/
theorem circuitDepartures_succ_eq_of_mem (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (hdeg : 1 ≤ G.deg o) (n : ℕ) (hT : G.circuitTime ρ o (n + 1) < ⊤) (x : V) (hx : x ∈ G.circuitRange ρ o n) :
    G.circuitDepartures ρ o (n + 1) x = G.deg x := by
  cases n with
  | zero =>
    -- `A_0 = {o}`, and the first circuit departs `o` exactly `deg o` times by definition
    have hxo : x = o := hx
    rw [hxo]
    exact G.circuitDepartures_one_eq_of_rotorPath hE ρ o hdeg hT o ⟨0, rfl⟩
  | succ m =>
    -- `T(m+1)` is finite, since it is at most `T(m+2) < ⊤`; let `t = T(m+1)`
    have hfin : G.circuitTime ρ o (m + 1) ≠ ⊤ :=
      ne_top_of_le_ne_top hT.ne (G.circuitTime_mono ρ o (Nat.le_succ (m + 1)))
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hfin
    have hTm : G.circuitTime ρ o (m + 1) = t := ht.symm
    rw [G.circuitDepartures_succ ρ o hdeg (m + 1) t hTm x]
    -- the walk restarted at `t`: its first circuit is complete, since `T(m+2) < ⊤`
    have hT' : G.circuitTime (G.rotorAt ρ o t) o 1 < ⊤ := by
      rw [G.circuitTime_succ ρ o hdeg (m + 1) t hTm] at hT
      refine lt_top_iff_ne_top.mpr (fun h => ?_)
      rw [h, add_top] at hT
      exact lt_irrefl _ hT
    obtain ⟨r, _, hrt, hXr⟩ := hx
    rw [hTm] at hrt
    have hr_le : r ≤ t := by exact_mod_cast hrt
    have hXt : G.rotorWalk ρ o t = o := (G.isCircuitEnd_of_circuitTime_eq ρ o (m + 1) t hTm).1.1
    rcases Nat.lt_or_ge r t with hrlt | hrge
    · -- `r < t`: following the rotors of `ρ'` from `x` leads to `X_t = o`
      obtain ⟨k, hk⟩ := G.exists_rotorNext_iterate_eq_rotorWalk ρ o t x ⟨r, hrlt, hXr⟩
      exact G.circuitDepartures_one_eq_of_rotorPath hE (G.rotorAt ρ o t) o hdeg hT' x ⟨k, hk.trans hXt⟩
    · -- `r = t`: then `x = X_t = o`, a path of length `0`
      have hrt_eq : r = t := le_antisymm hr_le hrge
      have hxo : x = o := by
        rw [← hXr, hrt_eq, hXt]
      rw [hxo]
      exact G.circuitDepartures_one_eq_of_rotorPath hE (G.rotorAt ρ o t) o hdeg hT' o ⟨0, rfl⟩

end LaplacianGrowth.Digraph
