---
id: classical_fpp.kv_pair
title: The common category of a pair
kind: definition
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses: []
source:
  spans:
  - artifact: classical-fpp-70
    locator: §2.2, p. 4, Theorem 2.3
lean:
  repository: fpp
  modules:
  - SharedGK.Modules.Representations
  declarations:
  - Langlands.HarishChandra.GK.isHC_iff
---

# The common category of a pair

Let $H=(\mathfrak g,K)$ be an algebraic Harish–Chandra pair. A module has a rational action of the whole group $K$ compatible with the Lie action and its differential. Morphisms intertwine both actions. The Harish–Chandra objects are the admissible modules finitely generated over the enveloping algebra. The two finiteness conditions are imposed on the objects of the Serre subcategory. The resolutions are taken in the ambient abelian category.

## Lean verification

[`isHC_iff`](../../../../../lean/SharedGK/Modules/Representations.lean#L34)
