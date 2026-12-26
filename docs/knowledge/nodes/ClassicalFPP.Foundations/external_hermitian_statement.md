---
id: classical_fpp.external_hermitian_statement
title: The proposition for the external Hermitian criterion
kind: definition
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.hc_module_def
- classical_fpp.real_parameter_def
source:
  spans:
  - artifact: classical-fpp-revised
    locator: Theorem 2.4
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ExternalHermitianCriterion
  declarations:
  - ClassicalFPP.HarishChandraAction.IsHermitian
  - ClassicalFPP.HarishChandraAction.IsIsomorphicToCartanTwist
  - ClassicalFPP.HarishChandraAction.HermitianCriterionStatement
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

**Statement.** An algebraic Harish–Chandra module is Hermitian if it admits a nondegenerate invariant Hermitian form. An isomorphism with its Cartan twist is a complex linear automorphism commuting with the compact coaction and intertwining the real Lie action with its composition with the Cartan involution.

**Statement of the external theorem.** For every irreducible Harish–Chandra module with real infinitesimal character, Hermiticity is equivalent to existence of such an isomorphism. The real infinitesimal character is defined through the action of the actual center of the enveloping algebra.

**Construction.**

1. Define Hermiticity and the isomorphism with the Cartan twist, and quantify over irreducible modules and their real infinitesimal characters.

**Scope.** The proposition is stated for the semisimple Cartan pairs used here. For an irreducible Harish–Chandra module, the square of a Cartan-twist isomorphism is a nonzero scalar by Schur's lemma. Dividing the isomorphism by a square root of that scalar gives the involution in the cited result. [Davis–Mason-Brown, Lemma 2.4](https://arxiv.org/pdf/2411.01372#page=7).
