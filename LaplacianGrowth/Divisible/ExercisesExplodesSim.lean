import LaplacianGrowth.Divisible.ExercisesExplodesKilled

/-!
# One killed round as toppling on an interval (`x.explodesbutlimitexists` (d))

`chapter-solutions.tex` (pin `65beea4`), lines 4585-4595. The configuration is `1 + E` with `E = Ex g h`: the excess
`g` off the origin, on one parity class, and `h` at the origin. "One round of random walk killed on reaching the
origin can be simulated sequentially in a finite interval: first topple the stable parity class, and then the class
with the excess" (lines 4586-4588): `round_sim`, with the stable class `foldl_stable` and the excess class
`foldl_excess` (its sites are not adjacent, so each sends half of its excess to each neighbour; the origin is never
toppled in a round, so it keeps what it receives). "Then topple the origin" (line 4590): `origin_sim`, which sends
half of `h` to each of `±1`, again on the original parity class, with mass `mass g + h` (`mass_gO`).
-/

namespace LaplacianGrowth.Explodes

open Digraph Polya

/-- The excess: `h` at the origin, `g` elsewhere. -/
noncomputable def Ex (g : ℤ → ℝ) (h : ℝ) (a : ℤ) : ℝ := if a = 0 then h else g a

/-- The configuration `1 + Ex g h` on `ℤ`. -/
noncomputable def cfg (g : ℤ → ℝ) (h : ℝ) : (Fin 1 → ℤ) → ℝ := fun x => 1 + Ex g h (x 0)

/-- Toppling the site `a` of `ℤ`. -/
noncomputable def tp (c : (Fin 1 → ℤ) → ℝ) (a : ℤ) : (Fin 1 → ℤ) → ℝ := (zd 1).divTopple c (ExercisesLine.site a)

theorem cfg_origin (g : ℤ → ℝ) (h : ℝ) : cfg g h 0 = 1 + h := by
  show 1 + Ex g h 0 = 1 + h
  rw [Ex, if_pos rfl]

/-- `σ = 1 + δ_0` is the configuration with excess `1` at the origin and none elsewhere. -/
theorem dirac_eq_cfg : diracPlusOne (0 : Fin 1 → ℤ) 1 = cfg 0 1 := by
  funext x
  show (1 + if x = 0 then (1 : ℝ) else 0) = 1 + Ex 0 1 (x 0)
  unfold Ex
  congr 1
  by_cases hx : x 0 = 0
  · rw [if_pos hx, if_pos (by rw [← zs_eta x, hx]; rfl)]
  · rw [if_neg hx, if_neg (fun h => hx (by rw [h]; rfl))]
    rfl

/-- A block of the toppling sequence given by a list: the configuration after it is the fold of the topplings. -/
theorem config_list (σ : (Fin 1 → ℤ) → ℝ) (s : ℕ → ℤ) (k : ℕ) (l : List ℤ)
    (hs : ∀ i (hi : i < l.length), s (k + i) = l[i]) :
    (zd 1).divConfig σ (fun n => ExercisesLine.site (s n)) (k + l.length) =
      l.foldl tp ((zd 1).divConfig σ (fun n => ExercisesLine.site (s n)) k) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    have h0 : s k = a := by
      have := hs 0 (by simp)
      rwa [Nat.add_zero, List.getElem_cons_zero] at this
    have h1 := ih (k + 1) fun i hi => by
      have := hs (i + 1) (by simp; omega)
      rw [show k + (i + 1) = k + 1 + i by ring] at this
      simpa using this
    rw [List.length_cons, show k + (l.length + 1) = k + 1 + l.length by ring, h1, List.foldl_cons, ← h0]
    rfl

/-- Toppling a stable site changes nothing. -/
theorem tp_stable (c : (Fin 1 → ℤ) → ℝ) (a : ℤ) (h : c (ExercisesLine.site a) ≤ 1) : tp c a = c := by
  unfold tp divTopple
  rw [max_eq_right (by linarith), zero_div, zero_smul, add_zero]

theorem foldl_stable (c : (Fin 1 → ℤ) → ℝ) (l : List ℤ) (h : ∀ a ∈ l, c (ExercisesLine.site a) ≤ 1) : l.foldl tp c = c := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, tp_stable c a (h a (by simp)), ih fun b hb => h b (by simp [hb])]

/-- The indicator of the sites of a list. -/
noncomputable def ind (l : List ℤ) (a : ℤ) : ℝ := if a ∈ l then 1 else 0

/-- The excess after toppling the sites of `l`, none adjacent to another, from the excess `E`. -/
noncomputable def Fl (E : ℤ → ℝ) (l : List ℤ) (a : ℤ) : ℝ :=
  E a * (1 - ind l a) + (E (a - 1) * ind l (a - 1) + E (a + 1) * ind l (a + 1)) / 2

/-- Toppling in turn sites that are pairwise not adjacent: each sends half of its excess to each neighbour (solution
lines 4551-4553 and 4586). -/
theorem foldl_excess (E : ℤ → ℝ) (l : List ℤ) (hnd : l.Nodup) (hadj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b + 1)
    (hnn : ∀ a ∈ l, 0 ≤ E a) :
    l.foldl tp (fun x => 1 + E (x 0)) = fun x => 1 + Fl E l (x 0) := by
  induction l using List.reverseRecOn with
  | nil =>
    funext x
    simp [Fl, ind]
  | append_singleton l w ih =>
    have hnd' : l.Nodup := hnd.sublist (List.sublist_append_left _ _)
    have hwl : w ∉ l := fun hw => List.disjoint_of_nodup_append hnd hw (List.mem_singleton_self w)
    have hw1 : w - 1 ∉ l := fun hw => hadj w (by simp) (w - 1) (by simp [hw]) (by ring)
    have hw2 : w + 1 ∉ l := fun hw => hadj (w + 1) (by simp [hw]) w (by simp) rfl
    rw [List.foldl_append, ih hnd' (fun a ha b hb => hadj a (by simp [ha]) b (by simp [hb]))
      (fun a ha => hnn a (by simp [ha]))]
    simp only [List.foldl_cons, List.foldl_nil]
    unfold tp
    rw [topple_zs]
    have hFw : Fl E l w = E w := by
      unfold Fl ind
      rw [if_neg hwl, if_neg hw1, if_neg hw2]
      ring
    rw [hFw, max_eq_left (hnn w (by simp))]
    funext x
    congr 1
    unfold Fl
    refine F_step_alg E (ind l) (ind (l ++ [w])) w (x 0) fun b => ?_
    unfold ind
    by_cases hb : b ∈ l
    · have hbw : b ≠ w := fun h => hwl (h ▸ hb)
      simp [hb, hbw]
    · by_cases hbw : b = w
      · subst hbw
        simp [hwl]
      · simp [hb, hbw]

/-- The sites `a ≠ 0` of `[-R, R]` with `a + p` even, from left to right. -/
def cls (R : ℕ) (p : ℤ) : List ℤ :=
  ((List.range (2 * R + 1)).map fun i : ℕ => (i : ℤ) - R).filter fun a => decide (a ≠ 0 ∧ (a + p) % 2 = 0)

theorem mem_cls (R : ℕ) (p a : ℤ) : a ∈ cls R p ↔ -(R : ℤ) ≤ a ∧ a ≤ R ∧ a ≠ 0 ∧ (a + p) % 2 = 0 := by
  simp only [cls, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h1, h2⟩
    exact ⟨by omega, by omega, h1, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have ht := Int.toNat_of_nonneg (show 0 ≤ a + R by omega)
    exact ⟨⟨(a + R).toNat, by omega, by omega⟩, h3, h4⟩

theorem cls_nodup (R : ℕ) (p : ℤ) : (cls R p).Nodup :=
  (List.Nodup.map (fun i j h => by
    have h' : (i : ℤ) - R = (j : ℤ) - R := h
    omega) (List.nodup_range (n := 2 * R + 1))).filter _

theorem cls_adj (R : ℕ) (p : ℤ) : ∀ a ∈ cls R p, ∀ b ∈ cls R p, a ≠ b + 1 := by
  intro a ha b hb
  rw [mem_cls] at ha hb
  omega

/-- One round on `[-R, R]` with the excess on the class `a + p` even: first the stable class, then the excess
class. -/
def rnd (R : ℕ) (p : ℤ) : List ℤ := cls R (p + 1) ++ cls R p

theorem Ex_ind {g : ℤ → ℝ} {M R : ℕ} {p : ℤ} (hg : Good g M p) (hMR : M ≤ R) (h : ℝ) (b : ℤ) :
    Ex g h b * ind (cls R p) b = g b := by
  unfold Ex ind
  by_cases hb0 : b = 0
  · subst hb0
    rw [if_pos rfl, if_neg (by rw [mem_cls]; omega), hg.1, mul_zero]
  · rw [if_neg hb0]
    by_cases hgb : g b = 0
    · rw [hgb, zero_mul]
    · have := hg.2.2 b hgb
      rw [if_pos (by rw [mem_cls]; omega), mul_one]

/-- One round of the walk killed at the origin, simulated on `[-R, R]` (solution lines 4586-4588): the excess off the
origin becomes `kup g` and the origin receives `(g(-1) + g(1))/2`. -/
theorem round_sim {g : ℤ → ℝ} {M R : ℕ} {p : ℤ} (hg : Good g M p) (hMR : M ≤ R) (h : ℝ) :
    (rnd R p).foldl tp (cfg g h) = cfg (kup g) (h + (g (-1) + g 1) / 2) := by
  have hst : (cls R (p + 1)).foldl tp (cfg g h) = cfg g h := foldl_stable _ _ fun a ha => by
    rw [mem_cls] at ha
    show 1 + Ex g h a ≤ 1
    have : Ex g h a = 0 := by
      unfold Ex
      rw [if_neg ha.2.2.1]
      by_contra hne
      have := hg.2.2 a hne
      omega
    rw [this]
    norm_num
  unfold rnd
  rw [List.foldl_append, hst]
  unfold cfg
  rw [foldl_excess (Ex g h) (cls R p) (cls_nodup R p) (cls_adj R p) fun a ha => by
    rw [mem_cls] at ha
    unfold Ex
    rw [if_neg ha.2.2.1]
    exact hg.2.1 a]
  funext x
  congr 1
  generalize x 0 = a
  unfold Fl
  have h1 : Ex g h a * (1 - ind (cls R p) a) = if a = 0 then h else 0 := by
    rw [mul_sub, mul_one, Ex_ind hg hMR h a]
    unfold Ex
    split_ifs with ha
    · subst ha
      rw [hg.1, sub_zero]
    · ring
  rw [h1, Ex_ind hg hMR h (a - 1), Ex_ind hg hMR h (a + 1)]
  unfold Ex kup
  split_ifs with ha
  · subst ha
    norm_num
  · ring

/-- The excess after toppling the origin: half of `h` to each of `±1`. -/
noncomputable def gO (g : ℤ → ℝ) (h : ℝ) (a : ℤ) : ℝ := g a + if a = 1 ∨ a = -1 then h / 2 else 0

/-- Toppling the origin (solution line 4590). -/
theorem origin_sim (g : ℤ → ℝ) (h : ℝ) (hh : 0 ≤ h) : tp (cfg g h) 0 = cfg (gO g h) 0 := by
  unfold tp cfg
  rw [topple_zs]
  funext x
  congr 1
  generalize x 0 = a
  rw [show Ex g h 0 = h from if_pos rfl, max_eq_left hh]
  unfold Ex gO
  split_ifs <;> first | (exfalso; omega) | ring

theorem Good.par {g : ℤ → ℝ} {M : ℕ} {p : ℤ} (hg : Good g M p) (p' : ℤ) (h : (p - p') % 2 = 0) : Good g M p' :=
  ⟨hg.1, hg.2.1, fun a ha => by
    have := hg.2.2 a ha
    omega⟩

theorem Good.origin {g : ℤ → ℝ} {M : ℕ} {p : ℤ} (hg : Good g M p) (hp : (1 + p) % 2 = 0) {h : ℝ} (hh : 0 ≤ h) :
    Good (gO g h) (M + 1) p := by
  refine ⟨by simp [Explodes.gO, hg.1], fun a => ?_, fun a ha => ?_⟩
  · unfold Explodes.gO
    have := hg.2.1 a
    split_ifs
    · positivity
    · linarith
  · unfold Explodes.gO at ha
    by_cases hga : g a = 0
    · rw [hga, zero_add] at ha
      split_ifs at ha with hor
      · push_cast
        omega
      · exact absurd rfl ha
    · have := hg.2.2 a hga
      push_cast
      omega

theorem mass_gO {g : ℤ → ℝ} {M : ℕ} {p : ℤ} (hg : Good g M p) (h : ℝ) : mass (gO g h) = mass g + h := by
  have sg : Summable g := summable_bsupp g M fun a ha => ⟨(hg.2.2 a ha).1, (hg.2.2 a ha).2.1⟩
  have s1 : Summable fun a : ℤ => if a = 1 then h / 2 else 0 := (hasSum_ite_eq 1 _).summable
  have s2 : Summable fun a : ℤ => if a = -1 then h / 2 else 0 := (hasSum_ite_eq (-1) _).summable
  have e : gO g h = fun a => g a + ((if a = 1 then h / 2 else 0) + (if a = -1 then h / 2 else 0)) := by
    funext a
    unfold Explodes.gO
    split_ifs <;> first | (exfalso; omega) | ring
  unfold mass
  simp only [e]
  rw [sg.tsum_add (s1.add s2), s1.tsum_add s2, tsum_ite_eq (1 : ℤ) (fun _ => h / 2),
    tsum_ite_eq (-1 : ℤ) (fun _ => h / 2)]
  ring

end LaplacianGrowth.Explodes
