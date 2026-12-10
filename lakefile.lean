import Lake

open Lake DSL

package LaplacianGrowth where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "81a5d257c8e410db227a6665ed08f64fea08e997"

/-- Brownian motion (existence, continuity, strong Markov property, exit times). Pinned to the last commit on
Lean v4.32.0 and Mathlib 81a5d257; import its modules one by one, never the whole `LatticeProb`. -/
require «lattice-probability» from git
  "https://github.com/nitromannitol/Lattice-Probability" @ "99cfc20cb60d38c947523641e991a84350e77309"


@[default_target]
lean_lib «LaplacianGrowth» where
  globs := #[.andSubmodules `LaplacianGrowth]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

/-- The comparator pairs (`LaplacianGrowthAudit/<Stem>/Challenge.lean`, `Solution.lean`), one per Statements file.
Not a default target: `lake build LaplacianGrowthAudit` builds them on demand. -/
lean_lib «LaplacianGrowthAudit» where
  globs := #[.submodules `LaplacianGrowthAudit]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.deprecated, true⟩
  ]
