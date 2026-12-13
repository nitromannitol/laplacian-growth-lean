import LaplacianGrowth.Rotor.Basic

/-!
# Rotor walk reaches the absorbing set (`l.rotor-hits-absorbing-set`)

`chapter-rotor-basic.tex` at 65beea4, lines 113-120: if the particle never enters `Z`, some vertex is visited infinitely
often (114-115, `exists_infinitely_visited`); then so is every out-neighbour, since each visit advances the rotor
(115-118, `infinitely_visited_head`); along a path to `Z` a vertex of `Z` is visited (118-119,
`infinitely_visited_reaches`, `no_avoid`).
-/

namespace LaplacianGrowth.Digraph

open Fin.NatCast Fin.CommRing

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

/-- In `Fin d` with `d ≠ 0`, `m` advances of the cyclic rotation `finRotate d` add `m`. -/
theorem finRotate_iterate_eq (d : ℕ) [NeZero d] (r : Fin d) (m : ℕ) :
    (finRotate d)^[m] r = r + (m : Fin d) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := NeZero.pos d; omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, finRotate_apply]
    push_cast
    ring

section Walk

variable {Z : Set V}

omit [Fintype V] in
/-- One step of the walk, when the particle is outside `Z`: the rotor at a vertex `u` where the particle
sits advances. -/
theorem walkStep_rotor_visit (p : G.RotorConfig Z × V) (hp : p.2 ∉ Z) (u : V) (hu : u ∉ Z) (h : p.2 = u) :
    (G.walkStep p).1 ⟨u, hu⟩ = finRotate (G.deg u) (p.1 ⟨u, hu⟩) := by
  have e : (G.walkStep p).1 = G.advance p.1 ⟨p.2, hp⟩ := by
    rw [walkStep, dif_pos hp]
  rw [e]
  simp only [advance]
  rw [if_pos (Subtype.ext h.symm)]

omit [Fintype V] in
/-- One step of the walk does not change the rotor at a vertex other than the particle's position. -/
theorem walkStep_rotor_other (p : G.RotorConfig Z × V) (hp : p.2 ∉ Z) (u : V) (hu : u ∉ Z) (h : p.2 ≠ u) :
    (G.walkStep p).1 ⟨u, hu⟩ = p.1 ⟨u, hu⟩ := by
  have e : (G.walkStep p).1 = G.advance p.1 ⟨p.2, hp⟩ := by
    rw [walkStep, dif_pos hp]
  rw [e]
  simp only [advance]
  rw [if_neg (fun hc => h (congrArg Subtype.val hc).symm)]

omit [Fintype V] in
/-- The particle moves to the head of the rotor's new direction. -/
theorem walkStep_head (p : G.RotorConfig Z × V) (hp : p.2 ∉ Z) :
    (G.walkStep p).2 = G.head p.2 ((G.walkStep p).1 ⟨p.2, hp⟩) := by
  have e : G.walkStep p = (G.advance p.1 ⟨p.2, hp⟩, G.head p.2 ((G.advance p.1 ⟨p.2, hp⟩) ⟨p.2, hp⟩)) := by
    rw [walkStep, dif_pos hp]
  rw [e]

omit [Fintype V] in
/-- The rotor at `u` after `n` steps: it has been advanced once per visit to `u` before time `n`. -/
theorem rotor_eq_iterate (R : ℕ → G.RotorConfig Z) (X : ℕ → V)
    (hRv : ∀ n (u : V) (hu : u ∉ Z), X n = u → R (n + 1) ⟨u, hu⟩ = finRotate (G.deg u) (R n ⟨u, hu⟩))
    (hRo : ∀ n (u : V) (hu : u ∉ Z), X n ≠ u → R (n + 1) ⟨u, hu⟩ = R n ⟨u, hu⟩)
    (u : V) (hu : u ∉ Z) (n : ℕ) :
    R n ⟨u, hu⟩ = (finRotate (G.deg u))^[Nat.count (fun k => X k = u) n] (R 0 ⟨u, hu⟩) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : X n = u
    · rw [hRv n u hu h, ih, (Nat.count_succ_eq_succ_count_iff (p := fun k => X k = u)).2 h,
        Function.iterate_succ_apply']
    · rw [hRo n u hu h, ih, (Nat.count_succ_eq_count_iff (p := fun k => X k = u)).2 h]

omit [Fintype V] in
/-- If `w` is visited infinitely often, then so is every out-neighbour of `w`. -/
theorem infinitely_visited_head (R : ℕ → G.RotorConfig Z) (X : ℕ → V) (hX : ∀ n, X n ∉ Z)
    (hRv : ∀ n (u : V) (hu : u ∉ Z), X n = u → R (n + 1) ⟨u, hu⟩ = finRotate (G.deg u) (R n ⟨u, hu⟩))
    (hRo : ∀ n (u : V) (hu : u ∉ Z), X n ≠ u → R (n + 1) ⟨u, hu⟩ = R n ⟨u, hu⟩)
    (hXd : ∀ n (u : V) (hu : u ∉ Z), X n = u → X (n + 1) = G.head u (R (n + 1) ⟨u, hu⟩))
    (w : V) (hwS : {n | X n = w}.Infinite) (i : Fin (G.deg w)) :
    {n | X n = G.head w i}.Infinite := by
  obtain ⟨n0, hn0⟩ := hwS.nonempty
  have hw : w ∉ Z := by
    have h0 : X n0 = w := hn0
    rw [← h0]
    exact hX n0
  -- the times of the visits to `w`, and the count of visits before each of them
  obtain ⟨T, hT1, hT2, hTmono⟩ : ∃ T : ℕ → ℕ, (∀ j, X (T j) = w) ∧
      (∀ j, Nat.count (fun k => X k = w) (T j) = j) ∧ StrictMono T :=
    ⟨Nat.nth (fun k => X k = w), Nat.nth_mem_of_infinite hwS, Nat.count_nth_of_infinite hwS,
      Nat.nth_strictMono hwS⟩
  -- after the `j`-th visit to `w` (counting from `0`), the particle goes to the head of the `(j+1)`-st direction
  have hdest : ∀ j, X (T j + 1) = G.head w ((finRotate (G.deg w))^[j + 1] (R 0 ⟨w, hw⟩)) := by
    intro j
    rw [hXd (T j) w hw (hT1 j), hRv (T j) w hw (hT1 j), rotor_eq_iterate G R X hRv hRo w hw (T j),
      hT2 j, Function.iterate_succ_apply']
  haveI : NeZero (G.deg w) := ⟨(Fin.pos (R 0 ⟨w, hw⟩)).ne'⟩
  have hd0 : ((G.deg w : ℕ) : Fin (G.deg w)) = 0 := Fin.natCast_self _
  apply Set.infinite_of_forall_exists_gt
  intro a
  have hN : a + 1 ≤ G.deg w * (a + 1) := Nat.le_mul_of_pos_left (a + 1) (NeZero.pos _)
  obtain ⟨j, hja, hj⟩ : ∃ j, a ≤ j ∧ (finRotate (G.deg w))^[j + 1] (R 0 ⟨w, hw⟩) = i := by
    refine ⟨(i - R 0 ⟨w, hw⟩).val + G.deg w * (a + 1) - 1, by omega, ?_⟩
    have e : (i - R 0 ⟨w, hw⟩).val + G.deg w * (a + 1) - 1 + 1
        = (i - R 0 ⟨w, hw⟩).val + G.deg w * (a + 1) := by omega
    rw [e, finRotate_iterate_eq, Nat.cast_add, Nat.cast_mul, hd0, zero_mul, add_zero,
      Fin.cast_val_eq_self]
    ring
  refine ⟨T j + 1, ?_, ?_⟩
  · show X (T j + 1) = G.head w i
    rw [hdest j, hj]
  · have := hTmono.le_apply (x := j)
    omega

omit [Fintype V] in
/-- If `w` is visited infinitely often, so is every vertex reachable from `w`. -/
theorem infinitely_visited_reaches (R : ℕ → G.RotorConfig Z) (X : ℕ → V) (hX : ∀ n, X n ∉ Z)
    (hRv : ∀ n (u : V) (hu : u ∉ Z), X n = u → R (n + 1) ⟨u, hu⟩ = finRotate (G.deg u) (R n ⟨u, hu⟩))
    (hRo : ∀ n (u : V) (hu : u ∉ Z), X n ≠ u → R (n + 1) ⟨u, hu⟩ = R n ⟨u, hu⟩)
    (hXd : ∀ n (u : V) (hu : u ∉ Z), X n = u → X (n + 1) = G.head u (R (n + 1) ⟨u, hu⟩))
    (w : V) (hwS : {n | X n = w}.Infinite) (z : V) (hz : G.Reaches w z) :
    {n | X n = z}.Infinite := by
  have h' : Relation.ReflTransGen G.Adj w z := hz
  clear hz
  induction h' with
  | refl => exact hwS
  | tail _ hadj ih =>
    obtain ⟨i, hi⟩ := hadj
    have := infinitely_visited_head G R X hX hRv hRo hXd _ ih i
    rwa [hi] at this

omit [DecidableEq V] in
/-- Some vertex is visited infinitely often (pigeonhole, `V` is finite). -/
theorem exists_infinitely_visited (X : ℕ → V) : ∃ v, {n | X n = v}.Infinite := by
  obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber X
  exact ⟨v, Set.infinite_coe_iff.1 hv⟩

/-- The rotor walk trajectory cannot avoid `Z` forever. -/
theorem no_avoid (R : ℕ → G.RotorConfig Z) (X : ℕ → V) (hX : ∀ n, X n ∉ Z)
    (hRv : ∀ n (u : V) (hu : u ∉ Z), X n = u → R (n + 1) ⟨u, hu⟩ = finRotate (G.deg u) (R n ⟨u, hu⟩))
    (hRo : ∀ n (u : V) (hu : u ∉ Z), X n ≠ u → R (n + 1) ⟨u, hu⟩ = R n ⟨u, hu⟩)
    (hXd : ∀ n (u : V) (hu : u ∉ Z), X n = u → X (n + 1) = G.head u (R (n + 1) ⟨u, hu⟩))
    (hpath : ∀ v, v ∉ Z → ∃ z ∈ Z, G.Reaches v z) : False := by
  obtain ⟨v, hvS⟩ := exists_infinitely_visited X
  obtain ⟨n0, hn0⟩ := hvS.nonempty
  have hv : v ∉ Z := by
    have h0 : X n0 = v := hn0
    rw [← h0]
    exact hX n0
  obtain ⟨z, hzZ, hreach⟩ := hpath v hv
  obtain ⟨n, hn⟩ := (infinitely_visited_reaches G R X hX hRv hRo hXd v hvS z hreach).nonempty
  have hXn : X n = z := hn
  exact hX n (by rw [hXn]; exact hzZ)

end Walk

theorem exists_iterate_walkStep_mem (Z : Set V) (_hZ : Z.Nonempty) (hpath : ∀ v, v ∉ Z → ∃ z ∈ Z, G.Reaches v z)
    (ρ : G.RotorConfig Z) (x : V) : ∃ n, (G.walkStep^[n] (ρ, x)).2 ∈ Z := by
  by_contra hcon
  have hcon' : ∀ n, (G.walkStep^[n] (ρ, x)).2 ∉ Z := fun n hn => hcon ⟨n, hn⟩
  have hstep : ∀ n, G.walkStep^[n + 1] (ρ, x) = G.walkStep (G.walkStep^[n] (ρ, x)) :=
    fun n => Function.iterate_succ_apply' _ _ _
  refine no_avoid G (fun n => (G.walkStep^[n] (ρ, x)).1) (fun n => (G.walkStep^[n] (ρ, x)).2) hcon'
    ?_ ?_ ?_ hpath
  · intro n u hu h
    show (G.walkStep^[n + 1] (ρ, x)).1 ⟨u, hu⟩ = finRotate (G.deg u) ((G.walkStep^[n] (ρ, x)).1 ⟨u, hu⟩)
    rw [hstep n]
    exact walkStep_rotor_visit G _ (hcon' n) u hu h
  · intro n u hu h
    show (G.walkStep^[n + 1] (ρ, x)).1 ⟨u, hu⟩ = (G.walkStep^[n] (ρ, x)).1 ⟨u, hu⟩
    rw [hstep n]
    exact walkStep_rotor_other G _ (hcon' n) u hu h
  · intro n u hu h
    show (G.walkStep^[n + 1] (ρ, x)).2 = G.head u ((G.walkStep^[n + 1] (ρ, x)).1 ⟨u, hu⟩)
    subst h
    rw [hstep n]
    exact walkStep_head G _ hu

end LaplacianGrowth.Digraph
