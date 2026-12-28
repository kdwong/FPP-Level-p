---
id: classical_fpp.rational_pair_subquotients
title: Submodules and quotients of algebraic pair modules
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.algebraic_cohomology_def
source:
  spans:
  - artifact: proof-classicalfpp-pairsubquotients
    locator: line 194, ClassicalFPP.Representations.StableSubmodule.quotientGK
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalComoduleExact
  - ClassicalFPP.PairSubquotients
  declarations:
  - ClassicalFPP.RationalComodule.kernel
  - ClassicalFPP.RationalComodule.quotient
  - ClassicalFPP.RationalComodule.quotientMap
  - ClassicalFPP.Representations.stableKernel
  - ClassicalFPP.Representations.stableImage
  - ClassicalFPP.Representations.StableSubmodule.asGK
  - ClassicalFPP.Representations.StableSubmodule.quotientGK
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Submodules and quotients of algebraic pair modules

**Statement.** Let $A$ be a complex coordinate bialgebra. The kernel of a morphism of right $A$-comodules inherits a coaction, as does the quotient by any right subcomodule. For algebraic pair modules, kernels and images are simultaneously stable under the Lie algebra and the coaction. Every simultaneously stable subspace and its quotient inherit the two actions, with differential agreement and covariance.

**Proof plan.**

1. Use exactness of tensoring over $\mathbb C$ for the kernel. Descend the coaction along the quotient projection and verify coassociativity and the counit identity after precomposing with the projection. For a pair morphism, use equivariance to prove stability under the Lie algebra. Restrict the two actions and use injectivity of the inclusion and its tensor with $A$ to verify compatibility. On a quotient, use surjectivity of the projection and of its tensor with the ambient Lie algebra.

**Scope.** These statements concern the category of algebraic pair modules before imposing admissibility or finite generation. The preservation of admissibility and finite generation for Harish–Chandra subquotients remains to be established.
