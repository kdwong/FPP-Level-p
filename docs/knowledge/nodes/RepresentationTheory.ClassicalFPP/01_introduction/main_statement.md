---
id: classical_fpp.main_statement
title: The Lean proposition for Theorem 1.1
kind: definition
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.hc_module_def
- classical_fpp.real_parameter_def
- classical_fpp.weakly_good_def
- classical_fpp.rational_level_def
- classical_fpp.first_level_core
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 2, Theorem 1.1
lean:
  repository: fpp
  modules:
  - ClassicalFPP.MainStatement
  declarations:
  - ClassicalFPP.FirstLevelIndefinitenessStatement
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# The proposition in Lean

**Statement.** For the supplied algebraic Cartan and compact weight data, state that an irreducible module with a nondegenerate invariant Hermitian form, real infinitesimal character outside the fundamental parallelepiped, and no proper weakly good realization has both signs on its first noncompact level.

**Proof plan.**

1. Combine the algebraic hypotheses with the rational tested subspace and the existing two-sign predicate in one proposition.

**Scope.** Lean has checked the proposition as a definition. The proof of [[node:classical_fpp.result_1_1|Theorem 1.1]] and the identification of the algebraic data for the manuscript groups remain open.
