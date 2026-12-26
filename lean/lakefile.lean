import Lake

open Lake DSL

package classicalFPP

/- The shared Harish-Chandra category and compact comodule equivalence belong to ABPTV. -/
require LanglandsLean from
  (System.FilePath.mk ((get_config? abptv).getD "vendor/ABPTV"))

lean_lib SharedGK where
  globs := #[.one `SharedGK]

lean_lib AlgebraicFPP where
  globs := #[.one `AlgebraicFPP]

@[default_target]
lean_lib ClassicalFPP
