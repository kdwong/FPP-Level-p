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
  - SharedGK.Basic
  - SharedGK.SubquotientCriterion
  - ClassicalFPP.PairSubquotients
  - AlgebraicFPP.HCObject
  declarations:
  - ClassicalFPP.Representations
  - ClassicalFPP.Representations.IsIrreducible
  - ClassicalFPP.Representations.StableSubmodule
  - ClassicalFPP.ABPTV.inCoordinates_hc
  - ClassicalFPP.ABPTV.inCoordinates_simple
  - Langlands.HarishChandra.GK.isSubquotient_iff
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Algebraic Harish–Chandra modules

**Definition.** Let $H=(\mathfrak g,K)$ be an algebraic Harish–Chandra pair. Write $\mathcal C(H)$ for the category of algebraic $(\mathfrak g,K)$-modules, with complex-linear maps intertwining both actions. Its full subcategory of Harish–Chandra modules is denoted by $\mathcal H(H)$. A submodule of $X\in\mathcal C(H)$ is a subspace stable under both $K$ and $\mathfrak g$. A subquotient of $X$ is a module isomorphic to $S/T$ for submodules $T\subseteq S\subseteq X$.

**Proposition.** For every $X\in\mathcal H(H)$, the object $X$ is simple in $\mathcal H(H)$ if and only if it is irreducible as an algebraic $(\mathfrak g,K)$-module.

**Proof.** The inclusion $\mathcal H(H)\hookrightarrow\mathcal C(H)$ is full and exact. It retains the given vector space and both actions. Every subspace stable under both actions defines a subobject in $\mathcal C(H)$, which belongs to $\mathcal H(H)$ since the latter is closed under subobjects. Conversely, the image of each subobject in $\mathcal H(H)$ is a subspace stable under both actions. Thus the two notions of simplicity exclude precisely the same nonzero proper subspaces. $\square$
