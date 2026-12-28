import Lake

open Lake DSL

package classicalFPP

/- The shared Harish-Chandra category and compact comodule equivalence belong to ABPTV. -/
require LanglandsLean from
  (System.FilePath.mk ((get_config? abptv).getD "vendor/ABPTV"))

lean_lib SharedGK where
  globs := #[.one `SharedGK]

/- The independent target for the algebraic statement and proof of Theorem 2.3. -/
@[default_target]
lean_lib AlgebraicFPP where
  globs := #[.one `AlgebraicFPP]

lean_lib ClassicalFPP
