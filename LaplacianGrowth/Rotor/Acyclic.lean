import LaplacianGrowth.Rotor.Actuate
import LaplacianGrowth.Rotor.Routing
import LaplacianGrowth.Graph.Distance

/-!
# Acyclic rotor configurations

`chapter-rotor-basic.tex`, lines 319-349: acyclic configurations exist (rotors along shortest paths to the sink), acyclic
means every rotor path reaches the sink, and the cycles of `σ(ρ)` avoid every vertex that fired (`l.rotor-last-departures`),
so routing preserves acyclicity.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V) {s : V}

omit [DecidableEq V] [Fintype V] in
/-- The rotor step at a vertex other than the sink is the head of its rotor. -/
theorem rotorNext_of_ne (ρ : G.RotorConfig {s}) {w : V} (hw : w ∉ ({s} : Set V)) :
    G.rotorNext ρ w = G.head w (ρ ⟨w, hw⟩) := by
  unfold rotorNext
  rw [dif_pos hw]

omit [DecidableEq V] [Fintype V] in
/-- The sink is fixed by the rotor step. -/
theorem rotorNext_sink (ρ : G.RotorConfig {s}) : G.rotorNext ρ s = s := by
  simp [rotorNext]

omit [DecidableEq V] [Fintype V] in
/-- An orbit that is periodic off `s` never reaches `s`. -/
theorem iterate_ne_of_periodic {f : V → V} (hfs : f s = s) {u : V} (hus : u ≠ s) {n : ℕ} (hn : 1 ≤ n)
    (hper : f^[n] u = u) : ∀ k, f^[k] u ≠ s := by
  intro k hk
  have hper' : ∀ j, f^[n * j] u = u := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show n * (j + 1) = n * j + n by ring, Function.iterate_add_apply, hper, ih]
  have h2 := hper' k
  rw [← Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hn), Function.iterate_add_apply, hk,
    Function.iterate_fixed hfs] at h2
  exact hus h2.symm

omit [DecidableEq V] [Fintype V] in
/-- Along a shortest-path rotor configuration, the distance to `s` drops by one at each step off `s`. -/
theorem distTo_rotorNext_succ {ρ : G.RotorConfig {s}}
    (hρ : ∀ v : {v : V // v ∉ ({s} : Set V)}, G.distTo s (G.head v.1 (ρ v)) + 1 = G.distTo s v.1)
    {w : V} (hw : w ≠ s) : G.distTo s (G.rotorNext ρ w) + 1 = G.distTo s w := by
  have hw' : w ∉ ({s} : Set V) := by simpa using hw
  rw [G.rotorNext_of_ne ρ hw']
  exact hρ ⟨w, hw'⟩

omit [Fintype V] in
/-- Iterates either reach `s` or have distance to `s` decreased by the number of steps. -/
theorem distTo_iterate_or (ρ : G.RotorConfig {s})
    (hstep : ∀ w, w ≠ s → G.distTo s (G.rotorNext ρ w) + 1 = G.distTo s w) (u : V) (k : ℕ) :
    (G.rotorNext ρ)^[k] u = s ∨ G.distTo s ((G.rotorNext ρ)^[k] u) + k = G.distTo s u := by
  induction k with
  | zero => exact Or.inr (by simp)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hfk : (G.rotorNext ρ)^[k] u = s
    · left
      rw [hfk, G.rotorNext_sink ρ]
    · right
      have h1 := hstep _ hfk
      rcases ih with h | h
      · exact absurd h hfk
      · omega

omit [Fintype V] in
/-- ROUTE DEVIATION (erratum E-005): `chapter-rotor-basic.tex` (book `65beea4`) lines 503-504, proof of
`l.recurrent-rotors-acyclic`, assert "There is an acyclic configuration, because every vertex has a directed path to
the sink" without a construction. Here each rotor points along the first edge of a shortest path to the sink
(`exists_head_distTo`); following the rotors then strictly decreases the distance to the sink, so there is no cycle. -/
theorem exists_isAcyclic (hs : G.IsGlobalSink s) : ∃ ρ : G.RotorConfig {s}, G.IsAcyclic ρ := by
  have hne : ∀ v : {v : V // v ∉ ({s} : Set V)}, v.1 ≠ s := fun v => by simpa using v.2
  obtain ⟨ρ, hρ⟩ : ∃ ρ : G.RotorConfig {s}, ∀ v : {v : V // v ∉ ({s} : Set V)},
      G.distTo s (G.head v.1 (ρ v)) + 1 = G.distTo s v.1 :=
    ⟨fun v => Classical.choose (G.exists_head_distTo hs (hne v)),
      fun v => Classical.choose_spec (G.exists_head_distTo hs (hne v))⟩
  refine ⟨ρ, ?_⟩
  intro u hu n hn hcyc
  have hus : u ≠ s := by simpa using hu
  rcases G.distTo_iterate_or ρ (fun w hw => G.distTo_rotorNext_succ hρ hw) u n with h | h
  · rw [hcyc] at h
    exact hus h
  · rw [hcyc] at h
    omega

omit [DecidableEq V] in
theorem isAcyclic_iff (_hs : G.IsGlobalSink s) (ρ : G.RotorConfig {s}) :
    G.IsAcyclic ρ ↔ ∀ u, ∃ n, (G.rotorNext ρ)^[n] u = s := by
  constructor
  · intro hac u
    by_contra hno
    simp only [not_exists] at hno
    have key : ∀ a b : ℕ, a < b → (G.rotorNext ρ)^[a] u = (G.rotorNext ρ)^[b] u → False := by
      intro a b hlt heq
      have hx : (G.rotorNext ρ)^[a] u ∉ ({s} : Set V) := by simpa using hno a
      have hfix : (G.rotorNext ρ)^[b - a] ((G.rotorNext ρ)^[a] u) = (G.rotorNext ρ)^[a] u := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
        exact heq.symm
      exact hac _ hx (b - a) (by omega) hfix
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (G.rotorNext ρ)^[k] u)
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h heq
    · exact key b a h heq.symm
  · intro h u hu n hn hcyc
    have hus : u ≠ s := by simpa using hu
    obtain ⟨k, hk⟩ := h u
    exact iterate_ne_of_periodic (G.rotorNext_sink ρ) hus hn hcyc k hk

/-- A list whose elements satisfy `P` somewhere splits at its last such element. -/
theorem exists_last_of_mem {α : Type*} (P : α → Prop) (l : List α) (h : ∃ w ∈ l, P w) :
    ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ P x ∧ ∀ v ∈ l₂, ¬ P v := by
  classical
  induction l with
  | nil =>
    obtain ⟨w, hw, _⟩ := h
    cases hw
  | cons a l ih =>
    by_cases hl : ∃ w ∈ l, P w
    · obtain ⟨l₁, x, l₂, rfl, hx, hl₂⟩ := ih hl
      exact ⟨a :: l₁, x, l₂, rfl, hx, hl₂⟩
    · obtain ⟨w, hw, hPw⟩ := h
      rcases List.mem_cons.1 hw with h1 | hw'
      · exact ⟨[], a, l, rfl, by rw [← h1]; exact hPw, fun v hv hPv => hl ⟨v, hv, hPv⟩⟩
      · exact absurd ⟨w, hw', hPw⟩ hl

omit [Fintype V] in
/-- Actuations avoiding `y` never remove a particle from `y`. -/
theorem sigma_le_actuateList_of_ne {Z : Set V} (y : V) (t : G.PRState Z) (q : List {v : V // v ∉ Z})
    (hq : ∀ v ∈ q, v.1 ≠ y) : t.σ y ≤ (G.actuateList t q).σ y := by
  induction q generalizing t with
  | nil => exact le_rfl
  | cons v q ih =>
    rw [actuateList_cons]
    have hv : v.1 ≠ y := hq v (List.mem_cons_self ..)
    refine le_trans ?_ (ih _ fun w hw => hq w (List.mem_cons_of_mem _ hw))
    show t.σ y ≤ (t.σ - Pi.single v.1 1 + Pi.single (G.head v.1 (G.advance t.ρ v v)) 1 : V → ℕ) y
    rw [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hv.symm]
    omega

omit [Fintype V] in
/-- A particle left at `y ∉ Z` by a stable end state must have been actuated at `y` later. -/
theorem exists_mem_of_stable {Z : Set V} (t : G.PRState Z) (q : List {v : V // v ∉ Z})
    (hst : (G.actuateList t q).IsStable) (y : V) (hy : y ∉ Z) (h1 : 1 ≤ t.σ y) :
    ∃ v ∈ q, v.1 = y := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have h2 := G.sigma_le_actuateList_of_ne y t q hno
  have h3 := hst y hy
  omega

omit [Fintype V] in
/-- The particle sent from `x` lands at a vertex with a particle. -/
theorem one_le_sigma_actuate_head (t : G.PRState {s}) (x : {v : V // v ∉ ({s} : Set V)}) :
    1 ≤ (G.actuate t x).σ (G.head x.1 ((G.actuate t x).ρ x)) := by
  show 1 ≤ (t.σ - Pi.single x.1 1 + Pi.single (G.head x.1 ((G.actuate t x).ρ x)) 1 : V → ℕ)
    (G.head x.1 ((G.actuate t x).ρ x))
  rw [Pi.add_apply, Pi.single_eq_same]
  omega

omit [Fintype V] in
/-- Core of `l.rotor-last-departures`: `x` is the last cycle vertex fired, and its last departure
feeds the next cycle vertex `y`, which must fire later: contradiction. -/
theorem false_of_arrival (u : V) (t : G.PRState {s}) (x : {v : V // v ∉ ({s} : Set V)})
    (l₂ : List {v : V // v ∉ ({s} : Set V)}) (hx : x ∉ l₂)
    (hst : (G.actuateList (G.actuate t x) l₂).IsStable)
    (hsO : ∀ k, (G.rotorNext (G.actuateList (G.actuate t x) l₂).ρ)^[k] u ≠ s)
    (hPx : ∃ k, (G.rotorNext (G.actuateList (G.actuate t x) l₂).ρ)^[k] u = x.1)
    (hno : ∀ v ∈ l₂, ¬ ∃ k, (G.rotorNext (G.actuateList (G.actuate t x) l₂).ρ)^[k] u = v.1) : False := by
  have hF : (G.actuateList (G.actuate t x) l₂).ρ x = (G.actuate t x).ρ x := by
    rw [actuateList_ρ, List.count_eq_zero.2 hx, Function.iterate_zero_apply]
  have hy : G.rotorNext (G.actuateList (G.actuate t x) l₂).ρ x.1 = G.head x.1 ((G.actuate t x).ρ x) := by
    rw [G.rotorNext_of_ne _ x.2]
    exact congrArg (G.head x.1) hF
  have hsig := G.one_le_sigma_actuate_head t x
  obtain ⟨k, hk⟩ := hPx
  obtain ⟨j, hj⟩ : ∃ j, (G.rotorNext (G.actuateList (G.actuate t x) l₂).ρ)^[j] u
      = G.head x.1 ((G.actuate t x).ρ x) :=
    ⟨k + 1, by rw [Function.iterate_succ_apply', hk, hy]⟩
  have hys : G.head x.1 ((G.actuate t x).ρ x) ∉ ({s} : Set V) :=
    fun h => hsO j (hj.trans (Set.mem_singleton_iff.1 h))
  obtain ⟨v, hv, hvy⟩ := G.exists_mem_of_stable (G.actuate t x) l₂ hst _ hys hsig
  exact hno v hv ⟨j, hj.trans hvy.symm⟩

omit [Fintype V] in
/-- Split of `l` at its last cycle vertex, then `false_of_arrival` on the rest. -/
theorem false_of_split (u : V) (s0 : G.PRState {s}) (l₁ l₂ : List {v : V // v ∉ ({s} : Set V)})
    (x : {v : V // v ∉ ({s} : Set V)})
    (hst : (G.actuateList s0 (l₁ ++ x :: l₂)).IsStable)
    (hsO : ∀ k, (G.rotorNext (G.actuateList s0 (l₁ ++ x :: l₂)).ρ)^[k] u ≠ s)
    (hPx : ∃ k, (G.rotorNext (G.actuateList s0 (l₁ ++ x :: l₂)).ρ)^[k] u = x.1)
    (hno : ∀ v ∈ l₂, ¬ ∃ k, (G.rotorNext (G.actuateList s0 (l₁ ++ x :: l₂)).ρ)^[k] u = v.1) : False := by
  have hfin : G.actuateList s0 (l₁ ++ x :: l₂) = G.actuateList (G.actuate (G.actuateList s0 l₁) x) l₂ := by
    rw [actuateList_append, actuateList_cons]
  rw [hfin] at hst hsO hPx hno
  exact G.false_of_arrival u (G.actuateList s0 l₁) x l₂ (fun hmem => hno x hmem hPx) hst hsO hPx hno

omit [Fintype V] in
/-- `l.rotor-last-departures`, library form. -/
theorem not_mem_of_rotorNext_cycle (_hs : G.IsGlobalSink s) (σ : V → ℕ) (ρ : G.RotorConfig {s})
    (l : List {v : V // v ∉ ({s} : Set V)}) (hl : G.IsLegalAct ⟨σ, ρ⟩ l) (hst : (G.actuateList ⟨σ, ρ⟩ l).IsStable)
    (u : V) (n : ℕ) (hn : 1 ≤ n) (hcyc : (G.rotorNext (G.actuateList ⟨σ, ρ⟩ l).ρ)^[n] u = u) :
    ∀ w ∈ l, ∀ k < n, w.1 ≠ (G.rotorNext (G.actuateList ⟨σ, ρ⟩ l).ρ)^[k] u := by
  by_cases hus : u = s
  · intro w _ k _ heq
    have hw : w.1 ≠ s := by simpa using w.2
    apply hw
    rw [heq, hus]
    exact Function.iterate_fixed (G.rotorNext_sink _) k
  · have hsO := iterate_ne_of_periodic (G.rotorNext_sink (G.actuateList ⟨σ, ρ⟩ l).ρ) hus hn hcyc
    have main : ¬ ∃ w ∈ l, ∃ k, (G.rotorNext (G.actuateList ⟨σ, ρ⟩ l).ρ)^[k] u = w.1 := by
      rintro hex
      obtain ⟨l₁, x, l₂, rfl, hxP, hno⟩ := exists_last_of_mem
        (fun v : {v : V // v ∉ ({s} : Set V)} => ∃ k, (G.rotorNext (G.actuateList ⟨σ, ρ⟩ l).ρ)^[k] u = v.1)
        l hex
      exact G.false_of_split u ⟨σ, ρ⟩ l₁ l₂ x hst hsO hxP hno
    intro w hw k _ heq
    exact main ⟨w, hw, k, heq.symm⟩

omit [Fintype V] in
theorem isAcyclic_of_routesTo (hs : G.IsGlobalSink s) {σ : V → ℕ} {ρ ρ' : G.RotorConfig {s}} (hρ : G.IsAcyclic ρ)
    (h : G.RoutesTo σ ρ ρ') : G.IsAcyclic ρ' := by
  obtain ⟨l, hl, hst, rfl⟩ := h
  intro u hu n hn hcyc
  have hus : u ≠ s := by simpa using hu
  have hsO := iterate_ne_of_periodic (G.rotorNext_sink (G.actuateList ⟨σ, ρ⟩ l).ρ) hus hn hcyc
  have hnot := G.not_mem_of_rotorNext_cycle hs σ ρ l hl hst u n hn hcyc
  -- Off the cycle, the final rotors agree with the original ones (no particle fired there).
  have hagree : ∀ v (hv : v ∉ ({s} : Set V)), (∀ w ∈ l, w.1 ≠ v) →
      G.rotorNext (G.actuateList ⟨σ, ρ⟩ l).ρ v = G.rotorNext ρ v := by
    intro v hv hvl
    have hc : l.count ⟨v, hv⟩ = 0 := List.count_eq_zero.2 fun hmem => hvl _ hmem rfl
    rw [G.rotorNext_of_ne _ hv, G.rotorNext_of_ne _ hv, G.actuateList_ρ, hc, Function.iterate_zero_apply]
  have hstep : ∀ k, k ≤ n → (G.rotorNext ρ)^[k] u = (G.rotorNext (G.actuateList ⟨σ, ρ⟩ l).ρ)^[k] u := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hkn : k < n := hk
      have hv : (G.rotorNext (G.actuateList ⟨σ, ρ⟩ l).ρ)^[k] u ∉ ({s} : Set V) := by
        simpa using hsO k
      have hvl : ∀ w ∈ l, w.1 ≠ (G.rotorNext (G.actuateList ⟨σ, ρ⟩ l).ρ)^[k] u :=
        fun w hw heq => hnot w hw k hkn heq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), hagree _ hv hvl]
  exact hρ u hu n hn ((hstep n le_rfl).trans hcyc)

end LaplacianGrowth.Digraph
