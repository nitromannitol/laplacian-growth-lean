import LaplacianGrowth.Rotor.Circuit

/-!
# The range of rotor walk (`chapter-rotor-basic.tex`, lines 1159-1270)

The range `R_t = {X_0, …, X_t}`; the ball degree sums `w(r) = ∑_{x ∈ B(o,r)} deg x` and `W(r) = ∑_{n<r} w(n)`; `W⁻¹(t)`,
the least `r` with `W(r) > t`; and `deg_max(t)`, the largest degree in `B(o, t)`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `w(r) = ∑_{x ∈ B(o,r)} deg x` (book line 1207). -/
noncomputable def ballDeg (o : V) (r : ℕ) : ℕ := ∑ᶠ x ∈ G.ballOut o r, G.deg x

/-- `W(r) = ∑_{n < r} w(n)` (book line 1209). -/
noncomputable def ballDegAcc (o : V) (r : ℕ) : ℕ := ∑ n ∈ Finset.range r, G.ballDeg o n

/-- `W⁻¹(t)`: the least `r` with `W(r) > t` (book line 1213). -/
noncomputable def ballDegAccInv (o : V) (t : ℕ) : ℕ := sInf {r | t < G.ballDegAcc o r}

/-- `deg_max(t)`: the largest degree of a vertex of `B(o, t)` (book lines 1213-1214). -/
noncomputable def ballMaxDeg (o : V) (t : ℕ) : ℕ := sSup (G.deg '' G.ballOut o t)

end LaplacianGrowth.Digraph
