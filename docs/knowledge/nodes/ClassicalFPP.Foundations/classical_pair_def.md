---
id: classical_fpp.classical_pair_def
title: Classical groups and algebraic Cartan pairs
kind: definition
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses: []
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 2, Theorem 1.1, group, module and infinitesimal character
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ClassicalGroup
  declarations:
  - ClassicalFPP.ClassicalLinearRealGroup
  - ClassicalFPP.CartanPair
  - ClassicalFPP.CartanPair.isCompl_k_p
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Classical groups and algebraic Cartan pairs

**Statement.** Specify a classical group by its real coordinate Hopf algebra and use left-invariant derivations for its Lie algebra. A supplied algebraic Cartan pair gives the decomposition $\mathfrak g=\mathfrak k\oplus\mathfrak p$.

**Proof plan.**

1. Use the classical Dynkin-type predicates on the simple ideals of the complexified Lie algebra. Extend the complementary eigenspaces of the real Cartan involution to the complex Lie algebra.

**Scope.** Lean checks the group and Cartan-pair definitions and proves complementarity. Identifying these data for the individual groups in the manuscript remains a separate step.
