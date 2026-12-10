import LaplacianGrowth.Rotor.CircuitBasic
import LaplacianGrowth.Rotor.CircuitVisit
import LaplacianGrowth.Rotor.Routing

/-!
# The first circuit departs `deg x` times from every `x` whose rotor path reaches `o` (`l.circuit-rotor-path`)

`chapter-rotor-basic.tex`, lines 894-917: induction on the length of the path of rotors from `x` to `o`. If `y` is the next
vertex, it is departed, hence entered, `deg y` times; each incoming edge of `y` is traversed at most once, so each exactly
once, in particular `(x, y)`; since `ρ(x) = (x, y)`, that is at the `deg(x)`th departure from `x`.
-/

namespace LaplacianGrowth.Digraph

open Fin.NatCast

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- For every `T`, entries into `y` at times `1, …, T` plus the indicator at time `0` equal the odometer at `T` plus the
indicator at time `T`. -/
theorem circRP_entries_identity (ρ : G.RotorConfig (∅ : Set V)) (o y : V) (T : ℕ) :
    Nat.count (fun r => G.rotorWalk ρ o (r + 1) = y) T + (if G.rotorWalk ρ o 0 = y then 1 else 0) =
      G.rotorOdometer ρ o T y + (if G.rotorWalk ρ o T = y then 1 else 0) := by
  induction T with
  | zero => simp [rotorOdometer]
  | succ n ih =>
    simp only [rotorOdometer, Nat.count_succ] at ih ⊢
    omega

/-- On a segment of walk that starts and ends at the same vertex, each vertex is entered as often as it is departed. -/
theorem card_entries_eq_card_departures (ρ : G.RotorConfig (∅ : Set V)) (o : V) (T : ℕ)
    (hT : G.rotorWalk ρ o T = o) (y : V) :
    Nat.count (fun r => G.rotorWalk ρ o (r + 1) = y) T = G.rotorOdometer ρ o T y := by
  have h := G.circRP_entries_identity ρ o y T
  have h0 : G.rotorWalk ρ o 0 = o := rfl
  rw [h0, hT] at h
  omega

/-- With `T = T(1)` finite, the departures of the first circuit from `y` are the odometer at `T`. -/
theorem circRP_departures_one_eq (ρ : G.RotorConfig (∅ : Set V)) (o : V) (T : ℕ) (hT : G.circuitTime ρ o 1 = T)
    (y : V) : G.circuitDepartures ρ o 1 y = (G.rotorOdometer ρ o T y : ℕ∞) := by
  have hset : {r : ℕ | G.circuitTime ρ o (1 - 1) ≤ (r : ℕ∞) ∧ (r : ℕ∞) < G.circuitTime ρ o 1 ∧
      G.rotorWalk ρ o r = y} = ↑((Finset.range T).filter (fun r => G.rotorWalk ρ o r = y)) := by
    ext r
    simp [circuitTime_zero, hT]
  unfold circuitDepartures rotorOdometer
  rw [hset, Set.encard_coe_eq_coe_finsetCard, Nat.count_eq_card_filter_range]

/-- If the first circuit is complete and has `deg y` departures from `y`, every incoming edge of `y` is traversed during
it. -/
theorem exists_rotorEdge_eq_of_departures (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (hdeg : 1 ≤ G.deg o) (T : ℕ) (hT : G.circuitTime ρ o 1 = T) (y : V)
    (hy : G.circuitDepartures ρ o 1 y = G.deg y) (p : (u : V) × Fin (G.deg u)) (hp : G.head p.1 p.2 = y) :
    ∃ r < T, G.rotorEdge ρ o r = p := by
  have hy' : y ∉ (∅ : Set V) := by simp
  haveI : NeZero (G.deg y) := ⟨(Fin.pos (ρ ⟨y, hy'⟩)).ne'⟩
  have hXT : G.rotorWalk ρ o T = o := (G.isCircuitEnd_of_circuitTime_eq ρ o 1 T hT).1.1
  have hodo : G.rotorOdometer ρ o T y = G.deg y := by
    have h := G.circRP_departures_one_eq ρ o T hT y
    rw [hy] at h
    exact_mod_cast h.symm
  -- the entries into `y` before `T`: exactly `deg y` of them
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.range T).filter (fun r => G.rotorWalk ρ o (r + 1) = y) :=
    ⟨_, rfl⟩
  have hScard : S.card = G.deg y := by
    rw [hS, ← Nat.count_eq_card_filter_range (fun r => G.rotorWalk ρ o (r + 1) = y) T,
      G.card_entries_eq_card_departures ρ o T hXT y, hodo]
  -- the in-edges of `y` form a finite set with `deg y` elements
  haveI : Finite {q : (u : V) × Fin (G.deg u) // G.head q.1 q.2 = y} :=
    Nat.finite_of_card_ne_zero (by rw [hE.2 y]; exact NeZero.ne _)
  haveI : Fintype {q : (u : V) × Fin (G.deg u) // G.head q.1 q.2 = y} := Fintype.ofFinite _
  have hmem : ∀ k ∈ S, G.head (G.rotorEdge ρ o k).1 (G.rotorEdge ρ o k).2 = y := by
    intro k hk
    rw [hS, Finset.mem_filter] at hk
    rw [G.head_rotorEdge ρ o k]
    exact hk.2
  have hlt : ∀ k ∈ S, k < T := by
    intro k hk
    rw [hS, Finset.mem_filter, Finset.mem_range] at hk
    exact hk.1
  let f : S → {q : (u : V) × Fin (G.deg u) // G.head q.1 q.2 = y} :=
    fun k => ⟨G.rotorEdge ρ o k.1, hmem k.1 k.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : G.rotorEdge ρ o a = G.rotorEdge ρ o b := congrArg Subtype.val hab
    have hTa : ((a : ℕ) : ℕ∞) < G.circuitTime ρ o 1 := by
      rw [hT]
      exact_mod_cast hlt a ha
    have hTb : ((b : ℕ) : ℕ∞) < G.circuitTime ρ o 1 := by
      rw [hT]
      exact_mod_cast hlt b hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab' (G.rotorEdge_ne_of_lt_circuitTime_one hE ρ o hdeg h hTb)
    · subst h
      rfl
    · exact absurd hab'.symm (G.rotorEdge_ne_of_lt_circuitTime_one hE ρ o hdeg h hTa)
  have hcard : Fintype.card S = Fintype.card {q : (u : V) × Fin (G.deg u) // G.head q.1 q.2 = y} := by
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card, hE.2 y]
    exact hScard
  obtain ⟨⟨r, hrS⟩, hr⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩).2 ⟨p, hp⟩
  exact ⟨r, hlt r hrS, congrArg Subtype.val hr⟩

/-- `l.circuit-rotor-path` (line 894). -/
theorem circuitDepartures_one_eq_of_rotorPath (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (hdeg : 1 ≤ G.deg o) (hT : G.circuitTime ρ o 1 < ⊤) (x : V) (hx : ∃ k, (G.rotorNext ρ)^[k] x = o) :
    G.circuitDepartures ρ o 1 x = G.deg x := by
  obtain ⟨T, hTeq⟩ := ENat.ne_top_iff_exists.mp hT.ne
  have hT' : G.circuitTime ρ o 1 = T := hTeq.symm
  -- induction on the length `k` of the rotor path from `x` to `o`, generalizing `x`
  have key : ∀ k : ℕ, ∀ x : V, (G.rotorNext ρ)^[k] x = o → G.circuitDepartures ρ o 1 x = G.deg x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have hxo : x = o := hx
      rw [hxo, G.circRP_departures_one_eq ρ o T hT' o, G.rotorOdometer_circuitTime ρ o 1 T hT', one_mul]
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply] at hx
      have hy := ih (G.rotorNext ρ x) hx
      have hx' : x ∉ (∅ : Set V) := by simp
      haveI : NeZero (G.deg x) := ⟨(Fin.pos (ρ ⟨x, hx'⟩)).ne'⟩
      have hhead : G.head x (ρ ⟨x, hx'⟩) = G.rotorNext ρ x := by
        unfold rotorNext
        rw [dif_pos hx']
      -- the in-edge `(x, ρ x)` is traversed during the first circuit
      obtain ⟨r, hr, hrp⟩ := G.exists_rotorEdge_eq_of_departures hE ρ o hdeg T hT' (G.rotorNext ρ x) hy
        ⟨x, ρ ⟨x, hx'⟩⟩ hhead
      have hWx : G.rotorWalk ρ o r = x := congrArg Sigma.fst hrp
      have hidx : ((G.rotorEdge ρ o r).2 : ℕ) = ((ρ ⟨x, hx'⟩ : Fin (G.deg x)) : ℕ) :=
        congrArg (fun q : (u : V) × Fin (G.deg u) => (q.2 : ℕ)) hrp
      -- the rotor at `x` has advanced `u_r(x) + 1` times, and returns to `ρ x`: so `deg x ∣ u_r(x) + 1`
      rw [G.rotorEdge_snd_val ρ o r x hWx hx', finRotate_iterate_eq] at hidx
      have hfin : ρ ⟨x, hx'⟩ + ((Nat.count (fun j => G.rotorWalk ρ o j = x) r + 1 : ℕ) : Fin (G.deg x)) =
          ρ ⟨x, hx'⟩ := Fin.ext hidx
      have hc : ((Nat.count (fun j => G.rotorWalk ρ o j = x) r + 1 : ℕ) : Fin (G.deg x)) = 0 :=
        add_left_cancel (hfin.trans (add_zero _).symm)
      have hdvd : G.deg x ∣ Nat.count (fun j => G.rotorWalk ρ o j = x) r + 1 := Fin.natCast_eq_zero.mp hc
      have hd : G.deg x ≤ Nat.count (fun j => G.rotorWalk ρ o j = x) r + 1 :=
        Nat.le_of_dvd (Nat.succ_pos _) hdvd
      have hcs : Nat.count (fun j => G.rotorWalk ρ o j = x) (r + 1) =
          Nat.count (fun j => G.rotorWalk ρ o j = x) r + 1 := by
        rw [Nat.count_succ]
        simp [hWx]
      have hle : Nat.count (fun j => G.rotorWalk ρ o j = x) (r + 1) ≤
          Nat.count (fun j => G.rotorWalk ρ o j = x) T :=
        Nat.count_monotone (fun j => G.rotorWalk ρ o j = x) (by omega)
      have hge : G.deg x ≤ G.rotorOdometer ρ o T x := by
        unfold rotorOdometer
        omega
      have h1 : G.rotorOdometer ρ o T x ≤ G.deg x := by
        have h := G.circuitDepartures_one_le hE ρ o hdeg x
        rw [G.circRP_departures_one_eq ρ o T hT' x] at h
        exact_mod_cast h
      rw [G.circRP_departures_one_eq ρ o T hT' x, le_antisymm h1 hge]
  obtain ⟨k, hk⟩ := hx
  exact key k x hk

end LaplacianGrowth.Digraph
