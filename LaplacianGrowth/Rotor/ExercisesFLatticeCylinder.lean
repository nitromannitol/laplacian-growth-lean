import LaplacianGrowth.Rotor.MirrorWalk
import Mathlib.Probability.Distributions.Uniform

/-!
# The mirror model on a cylinder (exercise `x.f-lattice-no-return`, solution lines 5292-5299)

`chapter-solutions.tex` (book `65beea4`), solution of `x.f-lattice-no-return`, second paragraph (lines 5292-5299), and
the hint `chapter-rotor-basic.tex` lines 2516-2517:

> Place independent mirrors of the same law at the vertices of the cylinder `(ℤ/(2t-1)ℤ) × {1, …, t-1}`, and attach a
> bottom end `(x, 0)` and a top end `(x, t)` to each column. Each mirror pairs the four edges at its vertex, so every path
> through the mirrors either is a closed loop or joins two ends. Since the number `2t-1` of bottom ends is odd, at least
> one bottom end is joined to a top end, so by rotational symmetry of the cylinder the end `(0,0)` is joined to a top end
> with probability at least `1/(2t-1)`.

Objects (`n` columns, height `h`; the exercise has `n = 2t-1`, `h = t`). A position is `(c, y) ∈ ℤ/nℤ × ℤ`; the vertices
with mirrors are the interior positions `1 ≤ y < h`, the ends are `(c, 0)` (bottom) and `(c, h)` (top). A mirror
configuration `m : Config n h` gives each interior vertex a mirror along `(1, 1)` (`true`) or `(1, -1)` (`false`),
acting on directions by the library's `reflectAlong`, the rule of the first-glance mirror walk (`MirrorWalk.lean`). A
dart `(p, d)` is the edge from `p` to `p + d`; the path through the mirrors moves from a dart to the next one by
`next m (p, d) = (p + d, reflectAlong (m (p + d)) d)`. The path from an end starts with the dart leaving that end
(`start`) and stops when it reaches an end (`hit`, `partner`).

| solution step (lines) | Lean |
|---|---|
| the mirror model on the cylinder with bottom and top ends (5292-5294) | `Config`, `mirror`, `next`, `path`, `start` |
| each mirror pairs the four edges at its vertex (5294-5295) | `next_injective`, `next_rev_next` (the pairing is reversible) |
| every path from an end joins two ends (5295-5296) | `exists_hit` (the path from an end reaches an end: FILL, a path that never reaches an end repeats a dart, and since `next` is injective it would return to its first dart, which leaves an end); `partner` |
| joining is a pairing of the ends: `partner` is a fixed-point-free involution (5295-5296) | `partner_partner`, `partner_ne` (FILL: the path traversed backwards is the path from the other end, `path_rev`; a path cannot join an end to itself, `partner_ne`, since a mirror never sends a direction back) |
| `2t-1` bottom ends, odd, cannot all be joined in pairs: some bottom end is joined to a top end (5296-5298) | `even_card_of_involution`, `exists_bottom_to_top` |
| rotational symmetry: `ℙ{(0,0) joined to a top end} ≥ 1/(2t-1)` (5298-5299) | `partner_rot`, `prob_bottom_to_top`, `cylinder_bound`; for the uniform law (independent mirrors, both orientations equally likely): `uniform_rot`, `cylinder_bound_uniform` |

For the comparison with the walk in the plane (solution lines 5301-5311, not part of this file): `hit_min` (before it
reaches an end, the path stays at interior vertices) and `row_head_path_le` (after `i + 1` darts the path from a bottom
end is at height at most `i + 1`).
-/

open MeasureTheory

namespace LaplacianGrowth.ExercisesFLattice.Cylinder

/-! ### Directions -/

/-- The four lattice directions. -/
def dirs : Finset (Fin 2 → ℤ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}

theorem reflect_mem : ∀ b : Bool, ∀ d ∈ dirs, reflectAlong b d ∈ dirs := by
  decide

/-- A mirror never sends a lattice direction back. -/
theorem reflect_ne_neg : ∀ b : Bool, ∀ d ∈ dirs, reflectAlong b d ≠ -d := by
  decide

theorem ne_neg_self : ∀ d ∈ dirs, d ≠ -d := by
  decide

theorem dir_cases : ∀ d ∈ dirs, (d 1 = -1 ∧ d = ![0, -1]) ∨ (d 1 = 1 ∧ d = ![0, 1]) ∨ d 1 = 0 := by
  decide

theorem reflect_neg (b : Bool) (δ : Fin 2 → ℤ) : reflectAlong b (-δ) = -reflectAlong b δ := by
  funext i
  fin_cases i <;> cases b <;> simp [reflectAlong]

/-! ### The cylinder, its mirrors and its paths -/

variable {n h : ℕ}

/-- The vertices with a mirror: `(c, i)` stands for the position `(c, i + 1)`, `1 ≤ i + 1 ≤ h - 1`. -/
abbrev Cyl (n h : ℕ) := ZMod n × Fin (h - 1)

/-- A mirror configuration: `true` is a mirror along `(1, 1)`, `false` a mirror along `(1, -1)`. -/
abbrev Config (n h : ℕ) := Cyl n h → Bool

/-- The interior positions `1 ≤ y < h` (the vertices with a mirror). -/
abbrev IsInterior (h : ℕ) (p : ZMod n × ℤ) : Prop := 1 ≤ p.2 ∧ p.2 < (h : ℤ)

/-- The mirror at a position (`false` off the interior, where it is never used). -/
def mirror (m : Config n h) (p : ZMod n × ℤ) : Bool :=
  if hp : 1 ≤ p.2 ∧ p.2 < (h : ℤ) then m (p.1, ⟨(p.2 - 1).toNat, by omega⟩) else false

/-- The position `p + d`. -/
def move (p : ZMod n × ℤ) (d : Fin 2 → ℤ) : ZMod n × ℤ := (p.1 + ((d 0 : ℤ) : ZMod n), p.2 + d 1)

/-- A dart `(p, d)`: the edge from `p` to `p + d`. -/
abbrev Dart (n : ℕ) := (ZMod n × ℤ) × (Fin 2 → ℤ)

/-- The head `p + d` of the dart `(p, d)`. -/
def head (x : Dart n) : ZMod n × ℤ := move x.1 x.2

/-- The reversed dart, from `p + d` to `p`. -/
def rev (x : Dart n) : Dart n := (head x, -x.2)

/-- The next dart of the path through the mirrors: the mirror at the head reflects the direction. -/
def next (m : Config n h) (x : Dart n) : Dart n := (head x, reflectAlong (mirror m (head x)) x.2)

/-- The path through the mirrors from the dart `x`. -/
def path (m : Config n h) (x : Dart n) (k : ℕ) : Dart n := (next m)^[k] x

/-- The ends: `(c, false)` is the bottom end `(c, 0)`, `(c, true)` the top end `(c, h)`. -/
abbrev End (n : ℕ) := ZMod n × Bool

/-- The dart leaving an end: north from a bottom end, south from a top end. -/
def start (h : ℕ) (e : End n) : Dart n :=
  ((e.1, if e.2 then (h : ℤ) else 0), if e.2 then ![0, -1] else ![0, 1])

/-- The end at a position of height `0` or `h`. -/
def endOf (h : ℕ) (p : ZMod n × ℤ) : End n := (p.1, decide (p.2 = (h : ℤ)))

theorem move_move_neg (p : ZMod n × ℤ) (d : Fin 2 → ℤ) : move (move p d) (-d) = p := by
  rcases p with ⟨a, r⟩
  simp only [move, Pi.neg_apply, Int.cast_neg, add_neg_cancel_right]

theorem head_eq (x : Dart n) : head x = move x.1 x.2 := rfl

theorem move_snd (p : ZMod n × ℤ) (d : Fin 2 → ℤ) : (move p d).2 = p.2 + d 1 := rfl

theorem head_rev (x : Dart n) : head (rev x) = x.1 :=
  move_move_neg x.1 x.2

theorem path_zero (m : Config n h) (x : Dart n) : path m x 0 = x := rfl

theorem path_succ (m : Config n h) (x : Dart n) (k : ℕ) : path m x (k + 1) = next m (path m x k) :=
  Function.iterate_succ_apply' (next m) k x

theorem tail_path_succ (m : Config n h) (x : Dart n) (k : ℕ) : (path m x (k + 1)).1 = head (path m x k) :=
  congrArg Prod.fst (path_succ m x k)

theorem dir_mem (m : Config n h) (x : Dart n) (hx : x.2 ∈ dirs) : ∀ k, (path m x k).2 ∈ dirs := by
  intro k
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [path_succ]
    exact reflect_mem _ _ ih

theorem start_dir_mem (e : End n) : (start h e).2 ∈ dirs := by
  obtain ⟨c, b⟩ := e
  show (if b then ![0, -1] else ![0, 1]) ∈ dirs
  cases b <;> decide

theorem start_not_interior (e : End n) : ¬ IsInterior h (start h e).1 := by
  obtain ⟨c, b⟩ := e
  cases b <;> simp [start, IsInterior]

theorem head_start_interior (h2 : 2 ≤ h) (e : End n) : IsInterior h (head (start h e)) := by
  obtain ⟨c, b⟩ := e
  cases b <;> simp [start, head, move, IsInterior] <;> omega

theorem endOf_start (h2 : 2 ≤ h) (e : End n) : endOf h (start h e).1 = e := by
  obtain ⟨c, b⟩ := e
  cases b
  · simp [start, endOf]
    omega
  · simp [start, endOf]

/-- Step (5294-5295): each mirror pairs the four edges at its vertex, so the passage from a dart to the next is injective. -/
theorem next_injective (m : Config n h) : Function.Injective (next m) := by
  intro x y hxy
  have h1 : head x = head y := congrArg Prod.fst hxy
  have h2 : reflectAlong (mirror m (head x)) x.2 = reflectAlong (mirror m (head y)) y.2 := congrArg Prod.snd hxy
  rw [h1] at h2
  have hd : x.2 = y.2 := by
    rw [← ExercisesFLattice.reflectAlong_reflectAlong (mirror m (head y)) x.2, h2, ExercisesFLattice.reflectAlong_reflectAlong]
  have hp : x.1 = y.1 := by
    have hx : x.1 = move (head x) (-x.2) := (move_move_neg x.1 x.2).symm
    have hy : y.1 = move (head y) (-y.2) := (move_move_neg y.1 y.2).symm
    rw [hx, hy, h1, hd]
  exact Prod.ext hp hd

/-- Step (5294-5295): the pairing is symmetric: from the reverse of the next dart, the next dart is the reverse dart. -/
theorem next_rev_next (m : Config n h) (x : Dart n) : next m (rev (next m x)) = rev x := by
  simp only [next, rev, head, move_move_neg, reflect_neg, ExercisesFLattice.reflectAlong_reflectAlong]

theorem next_ne_rev (m : Config n h) (x : Dart n) (hx : x.2 ∈ dirs) : next m x ≠ rev x := fun hxy =>
  reflect_ne_neg _ x.2 hx (congrArg Prod.snd hxy)

/-- The path traversed backwards: from the reverse of the `k`-th dart, the `i`-th dart is the reverse of the
`(k - i)`-th one. -/
theorem path_rev (m : Config n h) (x : Dart n) (k : ℕ) :
    ∀ i ≤ k, path m (rev (path m x k)) i = rev (path m x (k - i)) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [path_succ, ih (by omega)]
    have hk : path m x (k - i) = next m (path m x (k - (i + 1))) := by
      rw [← path_succ]
      congr 1
      omega
    rw [hk, next_rev_next]

/-- The last dart of a path, which leaves an interior vertex and reaches an end, is the reverse of the dart leaving that
end. -/
theorem rev_eq_start (_h2 : 2 ≤ h) {p : ZMod n × ℤ} {d : Fin 2 → ℤ} (hd : d ∈ dirs) (hp : IsInterior h p)
    (hq : ¬ IsInterior h (move p d)) : rev ((p, d) : Dart n) = start h (endOf h (move p d)) := by
  have hrow : (move p d).2 = p.2 + d 1 := rfl
  simp only [IsInterior] at hp hq
  rcases dir_cases d hd with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | h1
  · have hr : (move p ![0, -1]).2 = 0 := by omega
    have hb : decide ((move p ![0, -1]).2 = (h : ℤ)) = false := decide_eq_false (by omega)
    simp only [rev, head, start, endOf, hb, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext (Prod.ext rfl hr) (show (-![0, -1] : Fin 2 → ℤ) = ![0, 1] by decide)
  · have hr : (move p ![0, 1]).2 = h := by omega
    have hb : decide ((move p ![0, 1]).2 = (h : ℤ)) = true := decide_eq_true hr
    simp only [rev, head, start, endOf, hb, ↓reduceIte]
    exact Prod.ext (Prod.ext rfl hr) (show (-![0, 1] : Fin 2 → ℤ) = ![0, -1] by decide)
  · exact (hq ⟨by omega, by omega⟩).elim

/-! ### Rotations of the cylinder -/

/-- The rotation of the cylinder by `k` columns, acting on mirror configurations. -/
def rot (k : ZMod n) (m : Config n h) : Config n h := fun q => m (q.1 + k, q.2)

theorem mirror_rot (k : ZMod n) (m : Config n h) (p : ZMod n × ℤ) : mirror (rot k m) p = mirror m (p.1 + k, p.2) :=
  rfl

/-- The translation of a dart by `k` columns. -/
def tr (k : ZMod n) (x : Dart n) : Dart n := ((x.1.1 + k, x.1.2), x.2)

theorem head_tr (k : ZMod n) (x : Dart n) : head (tr k x) = ((head x).1 + k, (head x).2) := by
  show ((x.1.1 + k + ((x.2 0 : ℤ) : ZMod n), x.1.2 + x.2 1)) = ((x.1.1 + ((x.2 0 : ℤ) : ZMod n) + k, x.1.2 + x.2 1))
  rw [add_right_comm]

theorem next_tr (k : ZMod n) (m : Config n h) (x : Dart n) : next m (tr k x) = tr k (next (rot k m) x) := by
  refine Prod.ext ?_ ?_
  · exact head_tr k x
  · show reflectAlong (mirror m (head (tr k x))) x.2 = reflectAlong (mirror (rot k m) (head x)) x.2
    rw [head_tr, mirror_rot]

theorem path_tr (k : ZMod n) (m : Config n h) (x : Dart n) (i : ℕ) :
    path m (tr k x) i = tr k (path (rot k m) x i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [path_succ, path_succ, ih, next_tr]

/-! ### For the comparison with the walk in the plane -/

/-- After `i + 1` darts the path from a bottom end is at height at most `i + 1`. -/
theorem row_head_path_le (m : Config n h) (c : ZMod n) :
    ∀ i : ℕ, (head (path m (start h (c, false)) i)).2 ≤ i + 1 := by
  intro i
  induction i with
  | zero => simp [path_zero, head, start, move]
  | succ i ih =>
    have hd := dir_mem m (start h (c, false)) (start_dir_mem (c, false)) (i + 1)
    have hrow : (head (path m (start h (c, false)) (i + 1))).2 =
        (head (path m (start h (c, false)) i)).2 + (path m (start h (c, false)) (i + 1)).2 1 := by
      rw [head_eq, move_snd, tail_path_succ]
    rcases dir_cases _ hd with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 <;> omega

/-! ### Every path from an end joins two ends -/

variable [NeZero n]

/-- Step (5295-5296): the path from an end reaches an end. FILL: if all its darts led to interior vertices, the darts
after the first would lie in the finite set of darts at interior vertices, so two of them would coincide; since `next` is
injective the path would return to its first dart, which leaves an end, while every later dart leaves an interior
vertex. -/
theorem exists_hit (m : Config n h) (e : End n) : ∃ k, ¬ IsInterior h (head (path m (start h e) k)) := by
  by_contra hall
  push Not at hall
  have hfin : ({x : Dart n | IsInterior h x.1 ∧ x.2 ∈ dirs} : Set (Dart n)).Finite := by
    refine ((Set.finite_univ.prod (Set.finite_Icc (1 : ℤ) h)).prod dirs.finite_toSet).subset ?_
    intro x hx
    exact ⟨⟨Set.mem_univ _, hx.1.1, hx.1.2.le⟩, hx.2⟩
  have hmem : ∀ k, path m (start h e) (k + 1) ∈ {x : Dart n | IsInterior h x.1 ∧ x.2 ∈ dirs} := fun k =>
    ⟨by rw [tail_path_succ]; exact hall k, dir_mem m (start h e) (start_dir_mem e) (k + 1)⟩
  obtain ⟨a, b, hab, heq0⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
  have heq : path m (start h e) (a + 1) = path m (start h e) (b + 1) := heq0
  have h2 : path m (start h e) (b + 1) = (next m)^[a + 1] (path m (start h e) (b - a)) := by
    rw [path, path, ← Function.iterate_add_apply]
    congr 1
    omega
  rw [h2] at heq
  have h3 : start h e = path m (start h e) (b - a) := (Function.Injective.iterate (next_injective m) (a + 1)) heq
  have h4 : path m (start h e) (b - a) = next m (path m (start h e) (b - a - 1)) := by
    rw [← path_succ]
    congr 1
    omega
  have h5 : (start h e).1 = head (path m (start h e) (b - a - 1)) := congrArg Prod.fst (h3.trans h4)
  exact start_not_interior e (by rw [h5]; exact hall _)

/-- The number of darts of the path from `e` up to the dart that reaches an end. -/
def hit (m : Config n h) (e : End n) : ℕ := Nat.find (exists_hit m e)

/-- The end joined to `e` by the path through the mirrors. -/
def partner (m : Config n h) (e : End n) : End n := endOf h (head (path m (start h e) (hit m e)))

theorem hit_spec (m : Config n h) (e : End n) : ¬ IsInterior h (head (path m (start h e) (hit m e))) :=
  Nat.find_spec (exists_hit m e)

/-- Before it reaches an end, the path stays at interior vertices. -/
theorem hit_min (m : Config n h) (e : End n) : ∀ i < hit m e, IsInterior h (head (path m (start h e) i)) :=
  fun _ hi => not_not.1 (Nat.find_min (exists_hit m e) hi)

theorem hit_eq_of (m : Config n h) (e : End n) {k : ℕ} (hint : ∀ i < k, IsInterior h (head (path m (start h e) i)))
    (hk : ¬ IsInterior h (head (path m (start h e) k))) : hit m e = k :=
  (Nat.find_eq_iff (exists_hit m e)).2 ⟨hk, fun i hi => not_not.2 (hint i hi)⟩

theorem hit_pos (h2 : 2 ≤ h) (m : Config n h) (e : End n) : 1 ≤ hit m e := by
  by_contra h0
  have hz : hit m e = 0 := by omega
  have := hit_spec m e
  rw [hz, path_zero] at this
  exact this (head_start_interior h2 e)

/-- The data of the path from `e` at its last dart. -/
theorem last_dart (h2 : 2 ≤ h) (m : Config n h) (e : End n) :
    start h (partner m e) = rev (path m (start h e) (hit m e)) := by
  obtain ⟨j, hj⟩ : ∃ j, hit m e = j + 1 := ⟨hit m e - 1, by have := hit_pos h2 m e; omega⟩
  have hint : IsInterior h (path m (start h e) (hit m e)).1 := by
    rw [hj, tail_path_succ]
    exact hit_min m e j (by omega)
  exact (rev_eq_start h2 (dir_mem m _ (start_dir_mem e) _) hint (hit_spec m e)).symm

/-- Step (5295-5296): joining is a pairing of the ends: the path from the partner of `e` is the path from `e`
traversed backwards, so it ends at `e`. FILL: the book takes the pairing as evident from the mirrors pairing the edges. -/
theorem partner_partner (h2 : 2 ≤ h) (m : Config n h) (e : End n) : partner m (partner m e) = e := by
  obtain ⟨k, hk⟩ : ∃ k, hit m e = k := ⟨_, rfl⟩
  have hstart : start h (partner m e) = rev (path m (start h e) k) := by
    rw [last_dart h2 m e, hk]
  have hpath : ∀ i ≤ k, path m (start h (partner m e)) i = rev (path m (start h e) (k - i)) := by
    rw [hstart]
    exact path_rev m _ k
  have hhit : hit m (partner m e) = k := by
    refine hit_eq_of m _ (fun i hi => ?_) ?_
    · rw [hpath i hi.le, head_rev]
      obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
      rw [hj, tail_path_succ]
      exact hit_min m e j (by omega)
    · rw [hpath k le_rfl, head_rev, Nat.sub_self, path_zero]
      exact start_not_interior e
  show endOf h (head (path m (start h (partner m e)) (hit m (partner m e)))) = e
  rw [hhit, hpath k le_rfl, head_rev, Nat.sub_self, path_zero]
  exact endOf_start h2 e

/-- Step (5295-5296): no path joins an end to itself. FILL: otherwise the path would be its own reverse, so either a
dart would be its own reverse, or a mirror would send a direction back (`reflect_ne_neg`). -/
theorem partner_ne (h2 : 2 ≤ h) (m : Config n h) (e : End n) : partner m e ≠ e := by
  intro hpe
  obtain ⟨k, hk⟩ : ∃ k, hit m e = k := ⟨_, rfl⟩
  have hstart : start h e = rev (path m (start h e) k) := by
    rw [← hk, ← last_dart h2 m e, hpe]
  have hsym : ∀ i ≤ k, path m (start h e) i = rev (path m (start h e) (k - i)) := by
    intro i hi
    have := path_rev m (start h e) k i hi
    rw [← hstart] at this
    exact this
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hx := hsym j (by omega)
    rw [show k - j = j by omega] at hx
    exact ne_neg_self _ (dir_mem m _ (start_dir_mem e) j) (congrArg Prod.snd hx)
  · have hx := hsym (j + 1) (by omega)
    rw [show k - (j + 1) = j by omega, path_succ] at hx
    exact next_ne_rev m _ (dir_mem m _ (start_dir_mem e) j) hx

/-- A finite set closed under a fixed-point-free involution has an even number of elements. -/
theorem even_card_of_involution {α : Type*} [DecidableEq α] (σ : α → α) (hσ : ∀ a, σ (σ a) = a)
    (hfix : ∀ a, σ a ≠ a) : ∀ S : Finset α, (∀ a ∈ S, σ a ∈ S) → Even S.card := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have hsa : σ a ∈ S.erase a := Finset.mem_erase.2 ⟨hfix a, hS a ha⟩
      have hTsub : (S.erase a).erase (σ a) ⊂ S :=
        (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset ha)
      have hTinv : ∀ b ∈ (S.erase a).erase (σ a), σ b ∈ (S.erase a).erase (σ a) := by
        intro b hb
        obtain ⟨hb1, hb2⟩ := Finset.mem_erase.1 hb
        obtain ⟨hb3, hb4⟩ := Finset.mem_erase.1 hb2
        refine Finset.mem_erase.2 ⟨fun h' => hb3 ?_, Finset.mem_erase.2 ⟨fun h' => hb1 ?_, hS b hb4⟩⟩
        · rw [← hσ b, h', hσ a]
        · rw [← hσ b, h']
      have hc1 := Finset.card_erase_add_one hsa
      have hc2 := Finset.card_erase_add_one ha
      obtain ⟨r, hr⟩ := ih _ hTsub hTinv
      exact ⟨r + 1, by omega⟩

/-- Step (5296-5298): the number `n` of bottom ends is odd, so they cannot all be joined in pairs: some bottom end is
joined to a top end. -/
theorem exists_bottom_to_top (hn : Odd n) (h2 : 2 ≤ h) (m : Config n h) :
    ∃ c : ZMod n, (partner m (c, false)).2 = true := by
  by_contra hno
  push Not at hno
  let S : Finset (End n) := Finset.univ.image (fun c : ZMod n => ((c, false) : End n))
  have hS : ∀ e ∈ S, partner m e ∈ S := by
    intro e he
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 he
    have hb : (partner m (c, false)).2 = false := by simpa using hno c
    exact Finset.mem_image.2 ⟨(partner m (c, false)).1, Finset.mem_univ _, Prod.ext rfl hb.symm⟩
  have hev := even_card_of_involution (partner m) (partner_partner h2 m) (partner_ne h2 m) S hS
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1), Finset.card_univ, ZMod.card]
  rw [hcard] at hev
  exact (Nat.not_even_iff_odd.2 hn) hev

/-! ### Rotational symmetry -/

theorem hit_rot (m : Config n h) (c k : ZMod n) (b : Bool) : hit m (c + k, b) = hit (rot k m) (c, b) := by
  have key : ∀ i, IsInterior h (head (path m (start h (c + k, b)) i)) ↔
      IsInterior h (head (path (rot k m) (start h (c, b)) i)) := by
    intro i
    simp only [show start h (c + k, b) = tr k (start h (c, b)) from rfl, path_tr, head_tr, IsInterior]
  refine hit_eq_of m _ (fun i hi => (key i).2 (hit_min _ _ i hi)) ?_
  rw [key]
  exact hit_spec _ _

/-- Rotating the mirrors by `k` columns moves the end joined to the bottom end `(c + k, 0)` to the end joined to
`(c, 0)`; in particular one is a top end iff the other is. -/
theorem partner_rot (m : Config n h) (c k : ZMod n) (b : Bool) :
    (partner m (c + k, b)).2 = (partner (rot k m) (c, b)).2 := by
  show decide ((head (path m (start h (c + k, b)) (hit m (c + k, b)))).2 = (h : ℤ)) =
    decide ((head (path (rot k m) (start h (c, b)) (hit (rot k m) (c, b)))).2 = (h : ℤ))
  rw [hit_rot]
  simp only [show start h (c + k, b) = tr k (start h (c, b)) from rfl, path_tr, head_tr]

/-- Step (5298-5299): for any law of the mirrors invariant under the rotations of the cylinder, the end `(0, 0)` is
joined to a top end with probability at least `1/n`: the `n` events "`(c, 0)` is joined to a top end" have the same
probability (rotational symmetry) and cover the whole space (`exists_bottom_to_top`). -/
theorem prob_bottom_to_top (hn : Odd n) (h2 : 2 ≤ h) (μ : Measure (Config n h)) [IsProbabilityMeasure μ]
    (hrot : ∀ (k : ZMod n) (A : Set (Config n h)), μ (rot k ⁻¹' A) = μ A) :
    (n : ENNReal)⁻¹ ≤ μ {m | (partner m (0, false)).2 = true} := by
  have hAk : ∀ k : ZMod n, μ {m : Config n h | (partner m (k, false)).2 = true} =
      μ {m | (partner m (0, false)).2 = true} := by
    intro k
    rw [← hrot k {m | (partner m (0, false)).2 = true}]
    congr 1
    ext m
    show (partner m (k, false)).2 = true ↔ (partner (rot k m) (0, false)).2 = true
    rw [← partner_rot, zero_add]
  have hcover : (Set.univ : Set (Config n h)) ⊆ ⋃ k : ZMod n, {m | (partner m (k, false)).2 = true} :=
    fun m _ => Set.mem_iUnion.2 (exists_bottom_to_top hn h2 m)
  have h1 : (1 : ENNReal) ≤ ∑ k : ZMod n, μ {m : Config n h | (partner m (k, false)).2 = true} :=
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ ≤ μ (⋃ k : ZMod n, {m | (partner m (k, false)).2 = true}) := measure_mono hcover
      _ ≤ _ := measure_iUnion_fintype_le μ _
  rw [Finset.sum_congr rfl fun k _ => hAk k, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h1
  have hn0 : (n : ENNReal) ≠ 0 := by exact_mod_cast NeZero.ne n
  calc (n : ENNReal)⁻¹ = (n : ENNReal)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (n : ENNReal)⁻¹ * (n * μ {m | (partner m (0, false)).2 = true}) := by gcongr
    _ = μ {m | (partner m (0, false)).2 = true} := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n), one_mul]

/-- The bound of the solution (5298-5299) with `n = 2t - 1` columns and height `h = t`:
`ℙ{(0, 0) is joined to a top end} ≥ 1/(2t - 1)`, for any rotation-invariant law of the mirrors. -/
theorem cylinder_bound (t : ℕ) (ht : 2 ≤ t) (hn : n = 2 * t - 1) (μ : Measure (Config n t)) [IsProbabilityMeasure μ]
    (hrot : ∀ (k : ZMod n) (A : Set (Config n t)), μ (rot k ⁻¹' A) = μ A) :
    ENNReal.ofReal (1 / (2 * (t : ℝ) - 1)) ≤ μ {m | (partner m (0, false)).2 = true} := by
  have hodd : Odd n := ⟨t - 1, by omega⟩
  have hreal : 2 * (t : ℝ) - 1 = (n : ℝ) := by
    rw [hn, Nat.cast_sub (by omega : 1 ≤ 2 * t)]
    norm_num
  have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [hreal, one_div, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]
  exact prob_bottom_to_top hodd ht μ hrot

/-! ### The uniform law of the mirrors -/

/-- The law of independent mirrors, both orientations equally likely: the uniform law on the (finitely many) mirror
configurations, which is the product of the uniform laws at the vertices. -/
noncomputable def uniformMirrors (n h : ℕ) [NeZero n] : Measure (Config n h) :=
  (PMF.uniformOfFintype (Config n h)).toMeasure

instance (n h : ℕ) [NeZero n] : IsProbabilityMeasure (uniformMirrors n h) := by
  unfold uniformMirrors
  infer_instance

/-- The uniform law is invariant under the rotations of the cylinder. -/
theorem uniform_rot (k : ZMod n) (A : Set (Config n h)) : uniformMirrors n h (rot k ⁻¹' A) = uniformMirrors n h A := by
  let e : Config n h ≃ Config n h :=
    { toFun := rot k, invFun := rot (-k),
      left_inv := fun m => funext fun q => by simp [rot],
      right_inv := fun m => funext fun q => by simp [rot] }
  unfold uniformMirrors
  rw [PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
  refine Fintype.sum_equiv e _ _ (fun m => ?_)
  show (rot k ⁻¹' A).indicator _ m = A.indicator _ (rot k m)
  by_cases hm : rot k m ∈ A
  · rw [Set.indicator_of_mem (show m ∈ rot k ⁻¹' A from hm), Set.indicator_of_mem hm,
      PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]
  · rw [Set.indicator_of_notMem (show m ∉ rot k ⁻¹' A from hm), Set.indicator_of_notMem hm]

/-- The bound for independent mirrors, both orientations equally likely (solution lines 5292-5299). -/
theorem cylinder_bound_uniform (t : ℕ) (ht : 2 ≤ t) (hn : n = 2 * t - 1) :
    ENNReal.ofReal (1 / (2 * (t : ℝ) - 1)) ≤ uniformMirrors n t {m | (partner m (0, false)).2 = true} :=
  cylinder_bound t ht hn _ uniform_rot

end LaplacianGrowth.ExercisesFLattice.Cylinder
