import Lake
open Lake DSL

package FourRowsCheck where
  packagesDir := ".lake/pinned"
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib OAI where
  -- Serialize elaboration inside each large comparison module.
  weakLeanArgs := #["-j1", "-DElab.async=false", "-M13500"]
lean_lib PeriodJoin302

@[default_target] lean_lib FourRows
