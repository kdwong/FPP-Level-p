---
id: classical_fpp.pair
title: Algebraic Harish–Chandra modules
kind: definition
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.hc_module_def
- classical_fpp.rational_pair_subquotients
- classical_fpp.algebraic_hc_subquotients
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 2, Theorem 1.1, group, module and infinitesimal character
lean:
  repository: fpp
  modules:
  - ClassicalFPP.HarishChandra
  - ClassicalFPP.PairSubquotients
  - ClassicalFPP.HarishChandraSubquotients
  declarations:
  - ClassicalFPP.GKModule.StableSubmodule
  - ClassicalFPP.HarishChandraAction.IsIrreducible
  - ClassicalFPP.HarishChandraAction
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Algebraic Harish–Chandra modules

**Statement.** Let $\mathfrak g$ be the complexified Lie algebra and let $K$ be the complex algebraic group of a Cartan pair. An algebraic Harish–Chandra module is a finitely generated $U(\mathfrak g)$-module with a rational $K$-action and finite multiplicity of every irreducible rational $K$-type. The two actions agree on $\operatorname{Lie}(K)$, and the action map $\mathfrak g\otimes X\to X$ is $K$-equivariant. A submodule is a rational $K$-submodule stable under $\mathfrak g$.

**Proof plan.**

1. Use the coordinate Hopf algebra of $K$ for the rational action and the universal enveloping algebra for the Lie action. The inclusion of a submodule and the projection to its quotient intertwine both actions. Left Noetherianity of $U(\mathfrak g)$ and the induced maps on rational multiplicity spaces give the finiteness assertions.

**Scope.** Lean constructs Harish–Chandra submodules, kernels, and images for every specified algebraic Cartan pair. Quotients and cokernels use linear reductivity of $K$, expressed by rational splitting of surjections from finite-dimensional rational representations. The verification of this property for each concrete compact group in the paper remains part of its specialization.
