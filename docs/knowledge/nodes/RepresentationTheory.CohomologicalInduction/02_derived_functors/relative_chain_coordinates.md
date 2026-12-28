---
id: classical_fpp.relative_chain_coordinates
title: Exterior quotient coordinates and naturality of relative chains
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_lie_chain
- classical_fpp.relative_lie_quotient
source:
  spans:
  - artifact: proof-classicalfpp-relativeliechainnaturality
    locator: line 140, ClassicalFPP.LieCochain.relativeBoundary_natural
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RelativeChainCoordinates
  - ClassicalFPP.RelativeLieChainNaturality
  declarations:
  - ClassicalFPP.LieCochain.ker_quotientChainMap
  - ClassicalFPP.LieCochain.quotientChainMap_diagonal
  - ClassicalFPP.LieCochain.relativeChainQuotientEquiv
  - ClassicalFPP.LieCochain.exteriorChainMap_boundary
  - ClassicalFPP.LieCochain.relativeBoundary_natural
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Exterior quotient coordinates and naturality of relative chains

**Statement.** Let $\mathfrak h\subseteq\mathfrak a$ be a complex Lie subalgebra and let $U$ be an $\mathfrak a$-module. The relative chains identify canonically with the quotient of $\bigwedge^n(\mathfrak a/\mathfrak h)\otimes_{\mathbb C} U$ by the images of the diagonal actions of all $x\in\mathfrak h$. A Lie algebra homomorphism preserving the smaller Lie subalgebra, together with an intertwiner of the coefficient actions, induces a map of relative chains commuting with the boundary.

**Proof plan.**

1. A linear map out of $\bigwedge^n\mathfrak a\otimes U$ kills the horizontal relations precisely when its alternating cochain factors through $\mathfrak a/\mathfrak h$. The resulting exterior quotient map is surjective. Its kernel is therefore exactly the horizontal relations. Exterior projection commutes with the diagonal action of each $x\in\mathfrak h$, and the first isomorphism theorem gives the stated quotient.
2. On an exterior generator, applying the two intertwiners commutes with each bracket and each coefficient action in the boundary formula. The induced linear maps preserve the horizontal and diagonal relations, so this identity descends to relative chains. $\square$

**Scope.** These coordinates describe the relative Lie algebra chain terms. A rational compact action also descends when it preserves the pair and the coefficient action. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
