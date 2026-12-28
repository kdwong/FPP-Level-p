---
id: classical_fpp.exterior_action_product
title: Infinitesimal action on the complementary exterior pairing
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_lie_chain
- classical_fpp.complementary_exterior_duality
source:
  spans:
  - artifact: proof-classicalfpp-exterioractionproduct
    locator: line 123, ClassicalFPP.LieCochain.exteriorVolumePair_trace
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ExteriorActionProduct
  declarations:
  - ClassicalFPP.LieCochain.exteriorAction_wedgeProduct
  - ClassicalFPP.LieCochain.topExteriorAction_eq_trace
  - ClassicalFPP.LieCochain.exteriorVolumePair_trace
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Infinitesimal action on the complementary exterior pairing

**Statement.** Let $W$ be a finite-dimensional complex vector space and let $D\in\operatorname{End}_{\mathbb C}(W)$. Write $D_j$ for the induced infinitesimal action on $\bigwedge^jW$, given on an exterior product by the sum of the terms in which $D$ acts on one entry. If $m+n=\dim W$ and $\omega\in(\bigwedge^{m+n}W)^*$, then
$$
\omega(D_mx\wedge y)+\omega(x\wedge D_ny)
=\operatorname{tr}(D)\,\omega(x\wedge y)
\qquad
(x\in\bigwedge^mW,\ y\in\bigwedge^nW).
$$

**Proof plan.**

1. On a product of two decomposable exterior tensors the sum defining $D_{m+n}$ splits into the terms acting on the first tensor and the terms acting on the second. The decomposable tensors span the two exterior powers.
2. On the exterior product of a full ordered basis, only the diagonal entries of the matrix of $D$ survive alternation. Hence $D_{m+n}$ acts by $\operatorname{tr}(D)$. Apply $\omega$ to the resulting exterior multiplication identity. $\square$

**Scope.** This determines the infinitesimal determinant factor in the pairing of complementary exterior terms. The identity comparing the relative chain and cochain differentials also involves the bracket and coefficient terms. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
