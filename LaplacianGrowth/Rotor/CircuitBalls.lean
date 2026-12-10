import LaplacianGrowth.Rotor.CircuitGrowth

/-!
# Circuit ranges grow by their outer boundary; balls; rotors stabilize

`chapter-rotor-basic.tex`, lines 975-1108: eq. `circuit-growth-boundary` (`A_{n+1} ⊇ A_n ∪ ∂A_n`), `l.circuit-balls`
(`B(o, n) ⊆ A_n`) and `p.rotorstabilize`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- In a locally finite Eulerian digraph with `deg o ≥ 1`, every vertex has an out-edge. -/
theorem one_le_deg_of_isEulerianLF (hE : G.IsEulerianLF) (o : V) (hdeg : 1 ≤ G.deg o) (x : V) : 1 ≤ G.deg x := by
  by_cases hxo : x = o
  · rw [hxo]
    exact hdeg
  · have hr : Relation.ReflTransGen G.Adj x o := hE.1 x o
    rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, ⟨i, _⟩, _⟩
    · exact absurd h hxo
    · exact Fin.pos i

omit [DecidableEq V] in
/-- A path of length `n + 1` is a path of length `n` followed by one edge. -/
theorem reachesIn_succ_iff (n : ℕ) (x y : V) : G.ReachesIn (n + 1) x y ↔ ∃ z, G.ReachesIn n x z ∧ G.Adj z y := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro h
      cases h with
      | step hxw hrest =>
        cases hrest
        exact ⟨x, .refl x, hxw⟩
    · rintro ⟨z, hz, hzy⟩
      cases hz
      exact .step hzy (.refl _)
  | succ n ih =>
    constructor
    · intro h
      cases h with
      | step hxw hrest =>
        obtain ⟨z, hz, hzy⟩ := (ih _).1 hrest
        exact ⟨z, .step hxw hz, hzy⟩
    · rintro ⟨z, hz, hzy⟩
      cases hz with
      | step hxw hrest =>
        exact .step hxw ((ih _).2 ⟨z, hrest, hzy⟩)

/-- Helper: if the first circuit departs `x` exactly `deg x` times, then every out-edge index `i` of `x` is used by some
departure `r < T(1)`, i.e. `rotorEdge r = (x, i)`. Pigeonhole: the departure times map injectively, by their edge
indices (`rotorEdge_ne_of_lt_circuitTime_one`), into `Fin (deg x)`, and both sides have `deg x` elements. -/
theorem circBall_exists_rotorEdge (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (T : ℕ) (hT : G.circuitTime ρ o 1 = T) (x : V) (hx : G.circuitDepartures ρ o 1 x = G.deg x) (i : Fin (G.deg x)) :
    ∃ r < T, G.rotorEdge ρ o r = ⟨x, i⟩ := by
  classical
  have hcount : G.rotorOdometer ρ o T x = G.deg x := by
    have h := G.circRP_departures_one_eq ρ o T hT x
    rw [hx] at h
    exact_mod_cast h.symm
  obtain ⟨D, hD⟩ : ∃ D : Finset ℕ, D = (Finset.range T).filter (fun r => G.rotorWalk ρ o r = x) := ⟨_, rfl⟩
  have hmemD : ∀ r, r ∈ D ↔ r < T ∧ G.rotorWalk ρ o r = x := by
    intro r
    rw [hD, Finset.mem_filter, Finset.mem_range]
  have hcard : D.card = G.deg x := by
    rw [← hcount, hD]
    unfold rotorOdometer
    rw [Nat.count_eq_card_filter_range]
  have hmaps : ∀ r ∈ D, (G.rotorEdge ρ o r).2.val ∈ Finset.range (G.deg x) := by
    intro r hr
    have hw : (G.rotorEdge ρ o r).1 = x := ((hmemD r).1 hr).2
    exact Finset.mem_range.2 (lt_of_lt_of_eq (G.rotorEdge ρ o r).2.isLt (congrArg G.deg hw))
  have hinj : ∀ r ∈ D, ∀ r' ∈ D, (G.rotorEdge ρ o r).2.val = (G.rotorEdge ρ o r').2.val → r = r' := by
    intro r hr r' hr' hval
    have hr1 := (hmemD r).1 hr
    have hr2 := (hmemD r').1 hr'
    have hw : (G.rotorEdge ρ o r).1 = (G.rotorEdge ρ o r').1 := hr1.2.trans hr2.2.symm
    have hsig : G.rotorEdge ρ o r = G.rotorEdge ρ o r' :=
      Sigma.ext hw ((Fin.heq_ext_iff (congrArg G.deg hw)).2 hval)
    rcases lt_trichotomy r r' with hlt | heq | hgt
    · exact absurd hsig (G.rotorEdge_ne_of_lt_circuitTime_one hE ρ o hdeg hlt (by rw [hT]; exact_mod_cast hr2.1))
    · exact heq
    · exact absurd hsig.symm (G.rotorEdge_ne_of_lt_circuitTime_one hE ρ o hdeg hgt (by rw [hT]; exact_mod_cast hr1.1))
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (fun r _ => (G.rotorEdge ρ o r).2.val) hmaps
    (fun r r' hr hr' h => hinj r hr r' hr' h) (le_of_eq (by rw [hcard, Finset.card_range]))
  obtain ⟨r, hr, hval⟩ := hsurj i.val (Finset.mem_range.2 i.isLt)
  have hw : (G.rotorEdge ρ o r).1 = x := ((hmemD r).1 hr).2
  exact ⟨r, ((hmemD r).1 hr).1, Sigma.ext hw ((Fin.heq_ext_iff (congrArg G.deg hw)).2 hval.symm)⟩

/-- Helper: the walk at a time `r ≤ T(1)` lies in the first circuit range `A_1`. -/
theorem circBall_walk_mem_first (σ : G.RotorConfig (∅ : Set V)) (o : V) (T1 : ℕ) (hT1 : G.circuitTime σ o 1 = T1)
    (r : ℕ) (hr : r ≤ T1) : G.rotorWalk σ o r ∈ G.circuitRange σ o 1 := by
  show ∃ k : ℕ, G.circuitTime σ o 0 ≤ (k : ℕ∞) ∧ (k : ℕ∞) ≤ G.circuitTime σ o 1 ∧
    G.rotorWalk σ o k = G.rotorWalk σ o r
  refine ⟨r, ?_, ?_, rfl⟩
  · rw [G.circuitTime_zero]
    exact zero_le
  · rw [hT1]
    exact_mod_cast hr

/-- Book eq. `circuit-growth-boundary` (lines 975-984): a complete `(n+1)`st circuit traverses every out-edge of every
`x ∈ A_n`, so `A_{n+1}` contains `A_n` and all out-neighbours of `A_n`. -/
theorem circuitRange_succ_supset (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (n : ℕ) (hT : G.circuitTime ρ o (n + 1) < ⊤) :
    G.circuitRange ρ o n ∪ {y | ∃ x ∈ G.circuitRange ρ o n, G.Adj x y} ⊆ G.circuitRange ρ o (n + 1) := by
  have hTn : G.circuitTime ρ o n ≠ ⊤ := ne_top_of_le_ne_top hT.ne (G.circuitTime_mono ρ o (Nat.le_succ n))
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hTn
  have hT' : G.circuitTime (G.rotorAt ρ o t) o 1 < ⊤ := by
    refine lt_top_iff_ne_top.mpr (fun h => ?_)
    rw [G.circuitTime_succ ρ o hdeg n t ht.symm, h, add_top] at hT
    exact lt_irrefl _ hT
  obtain ⟨T1, hT1⟩ := ENat.ne_top_iff_exists.mp hT'.ne
  have hT1' : G.circuitTime (G.rotorAt ρ o t) o 1 = T1 := hT1.symm
  rw [G.circuitRange_succ ρ o hdeg n t ht.symm]
  -- every `x ∈ A_n` is visited by the first circuit of the walk restarted at `T(n)`, and so are its out-neighbours
  have key : ∀ x ∈ G.circuitRange ρ o n, x ∈ G.circuitRange (G.rotorAt ρ o t) o 1 ∧
      ∀ i : Fin (G.deg x), G.head x i ∈ G.circuitRange (G.rotorAt ρ o t) o 1 := by
    intro x hx
    have hdep : G.circuitDepartures (G.rotorAt ρ o t) o 1 x = G.deg x :=
      (G.circuitDepartures_succ ρ o hdeg n t ht.symm x).symm.trans
        (G.circuitDepartures_succ_eq_of_mem hE ρ o hdeg n hT x hx)
    have hpos : 1 ≤ G.deg x := G.one_le_deg_of_isEulerianLF hE o hdeg x
    refine ⟨?_, fun i => ?_⟩
    · obtain ⟨r, hr, hre⟩ := G.circBall_exists_rotorEdge hE (G.rotorAt ρ o t) o hdeg T1 hT1' x hdep ⟨0, by omega⟩
      have hw : G.rotorWalk (G.rotorAt ρ o t) o r = x := congrArg Sigma.fst hre
      rw [← hw]
      exact G.circBall_walk_mem_first (G.rotorAt ρ o t) o T1 hT1' r hr.le
    · obtain ⟨r, hr, hre⟩ := G.circBall_exists_rotorEdge hE (G.rotorAt ρ o t) o hdeg T1 hT1' x hdep i
      have hhead : G.head x i = G.rotorWalk (G.rotorAt ρ o t) o (r + 1) := by
        have h := G.head_rotorEdge (G.rotorAt ρ o t) o r
        rw [hre] at h
        exact h
      rw [hhead]
      exact G.circBall_walk_mem_first (G.rotorAt ρ o t) o T1 hT1' (r + 1) (by omega)
  rintro y (hy | ⟨x, hx, i, rfl⟩)
  · exact (key y hy).1
  · exact (key x hx).2 i

/-- `l.circuit-balls` (line 1062). -/
theorem ballOut_subset_circuitRange (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (n : ℕ) (hT : G.circuitTime ρ o n < ⊤) : G.ballOut o n ⊆ G.circuitRange ρ o n := by
  induction n with
  | zero =>
    rintro y ⟨k, hk, hreach⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    cases hreach
    exact Set.mem_singleton _
  | succ m ih =>
    have hTm : G.circuitTime ρ o m < ⊤ := lt_of_le_of_lt (G.circuitTime_mono ρ o (Nat.le_succ m)) hT
    have hsub : G.ballOut o m ⊆ G.circuitRange ρ o m := ih hTm
    have hup : ∀ y, y ∈ G.circuitRange ρ o m → y ∈ G.circuitRange ρ o (m + 1) := fun y hy =>
      G.circuitRange_succ_supset hE ρ o hdeg m hT (Set.mem_union_left _ hy)
    have hout : ∀ x ∈ G.circuitRange ρ o m, ∀ y, G.Adj x y → y ∈ G.circuitRange ρ o (m + 1) := fun x hx y hxy =>
      G.circuitRange_succ_supset hE ρ o hdeg m hT
        (Set.mem_union_right _ (show y ∈ {y | ∃ x ∈ G.circuitRange ρ o m, G.Adj x y} from ⟨x, hx, hxy⟩))
    rintro y ⟨k, hk, hreach⟩
    by_cases hkm : k ≤ m
    · have hy : y ∈ G.ballOut o m := ⟨k, hkm, hreach⟩
      exact hup y (hsub hy)
    · obtain rfl : k = m + 1 := by omega
      obtain ⟨z, hz, hzy⟩ := (G.reachesIn_succ_iff m o y).1 hreach
      have hzb : z ∈ G.ballOut o m := ⟨m, le_rfl, hz⟩
      exact hout z (hsub hzb) y hzy

/-- Helper: the circuit ranges increase: `A_n ⊆ A_m` for `n ≤ m` (by `circuitRange_succ_supset`). -/
theorem circBall_circuitRange_mono (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (hall : ∀ n, G.circuitTime ρ o n < ⊤) (n m : ℕ) (hnm : n ≤ m) :
    G.circuitRange ρ o n ⊆ G.circuitRange ρ o m := by
  induction m, hnm using Nat.le_induction with
  | base => exact subset_rfl
  | succ k _ ih =>
    intro y hy
    exact G.circuitRange_succ_supset hE ρ o hdeg k (hall (k + 1)) (Set.mem_union_left _ (ih hy))

/-- Helper: from `T(m)` to `T(m+1)` the rotor at `x ∈ A_m` makes exactly one full turn, so it returns to its position. -/
theorem circBall_rotorAt_succ (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (m : ℕ) (hT : G.circuitTime ρ o (m + 1) < ⊤) (x : V) (hx : x ∈ G.circuitRange ρ o m) (hxv : x ∉ (∅ : Set V)) :
    G.rotorAt ρ o (G.circuitTime ρ o (m + 1)).toNat ⟨x, hxv⟩ =
      G.rotorAt ρ o (G.circuitTime ρ o m).toNat ⟨x, hxv⟩ := by
  have hTm : G.circuitTime ρ o m ≠ ⊤ := ne_top_of_le_ne_top hT.ne (G.circuitTime_mono ρ o (Nat.le_succ m))
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hTm
  have hT' : G.circuitTime (G.rotorAt ρ o a) o 1 < ⊤ := by
    refine lt_top_iff_ne_top.mpr (fun h => ?_)
    have hb := hT
    rw [G.circuitTime_succ ρ o hdeg m a ha.symm, h, add_top] at hb
    exact lt_irrefl _ hb
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hT'.ne
  have hb : G.circuitTime ρ o (m + 1) = ((a + c : ℕ) : ℕ∞) := by
    rw [G.circuitTime_succ ρ o hdeg m a ha.symm, ← hc, ENat.coe_add]
  have hX : G.rotorWalk ρ o a = o := (G.isCircuitEnd_of_circuitTime_eq ρ o m a ha.symm).1.1
  have hdep : G.circuitDepartures (G.rotorAt ρ o a) o 1 x = G.deg x :=
    (G.circuitDepartures_succ ρ o hdeg m a ha.symm x).symm.trans
      (G.circuitDepartures_succ_eq_of_mem hE ρ o hdeg m hT x hx)
  -- the odometer at `x` grows by `deg x` during the `(m+1)`st circuit
  have hodo_c : G.rotorOdometer (G.rotorAt ρ o a) o c x = G.deg x := by
    have h := G.circRP_departures_one_eq (G.rotorAt ρ o a) o c hc.symm x
    rw [hdep] at h
    exact_mod_cast h.symm
  have hodo : G.rotorOdometer ρ o (a + c) x = G.rotorOdometer ρ o a x + G.deg x := by
    rw [G.rotorOdometer_add ρ o a c x, hX, hodo_c]
  have hpos : 1 ≤ G.deg x := G.one_le_deg_of_isEulerianLF hE o hdeg x
  haveI : NeZero (G.deg x) := ⟨by omega⟩
  have hR : ∀ k, G.rotorAt ρ o k ⟨x, hxv⟩ = (finRotate (G.deg x))^[G.rotorOdometer ρ o k x] (ρ ⟨x, hxv⟩) :=
    fun k => G.rotor_formula ρ o k x hxv
  rw [hb, ← ha, ENat.toNat_coe, ENat.toNat_coe, hR, hR, hodo, finRotate_iterate_eq, finRotate_iterate_eq]
  congr 1
  apply Fin.ext
  simp [Fin.val_natCast, Nat.add_mod_right]

/-- `p.rotorstabilize` (line 1082). -/
theorem rotorAt_circuitTime_eq (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (hall : ∀ n, G.circuitTime ρ o n < ⊤) (n N : ℕ) (hnN : n ≤ N) (x : V) (hx : x ∈ G.circuitRange ρ o n) :
    G.rotorAt ρ o (G.circuitTime ρ o N).toNat ⟨x, by simp⟩ = G.rotorAt ρ o (G.circuitTime ρ o n).toNat ⟨x, by simp⟩ := by
  induction N, hnN using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    have hxm : x ∈ G.circuitRange ρ o m := G.circBall_circuitRange_mono hE ρ o hdeg hall n m hnm hx
    rw [G.circBall_rotorAt_succ hE ρ o hdeg m (hall (m + 1)) x hxm (by simp), ih]

end LaplacianGrowth.Digraph
