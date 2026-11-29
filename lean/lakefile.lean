import Lake

open Lake DSL

package classicalFPP

require LanglandsLean from git
  "https://github.com/kdwong/ABPTV.git" @
  "c3863ce916cae85f3bc6f228628ff3afd87627e1" / "lean"

@[default_target]
lean_lib ClassicalFPP
