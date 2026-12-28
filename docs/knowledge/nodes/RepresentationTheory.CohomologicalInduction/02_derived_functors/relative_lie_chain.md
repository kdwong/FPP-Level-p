---
id: classical_fpp.relative_lie_chain
title: Relative Chevalley–Eilenberg chains and evaluation
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_lie_cohomology
- classical_fpp.lie_chain_boundary
source:
  spans:
  - artifact: proof-classicalfpp-relativeliechain
    locator: line 192, ClassicalFPP.LieCochain.relativeChainHomEquiv_boundary
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RelativeLieChain
  declarations:
  - ClassicalFPP.LieCochain.relativeRelations_le_ker_iff
  - ClassicalFPP.LieCochain.boundary_respects_relativeRelations
  - ClassicalFPP.LieCochain.relativeBoundary_square_zero
  - ClassicalFPP.LieCochain.relativeChainComplex
  - ClassicalFPP.LieCochain.relativeChainHomEquiv
  - ClassicalFPP.LieCochain.relativeChainHomEquiv_boundary
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Relative Chevalley–Eilenberg chains and evaluation

**Statement.** Let $\mathfrak h\subseteq\mathfrak a$ be a complex Lie subalgebra and let $U$ be an $\mathfrak a$-module. Form the quotient $C_n^{\mathrm{rel}}$ of $\bigwedge^n\mathfrak a\otimes U$ by the span of tensors whose first exterior argument lies in $\mathfrak h$ and by the images of the diagonal actions of all $x\in\mathfrak h$. The Chevalley–Eilenberg boundary induces a differential on $C_\bullet^{\mathrm{rel}}$. For every complex vector space $E$, evaluation gives an isomorphism of cochain complexes
$$
\operatorname{Hom}_{\mathbb C}(C_\bullet^{\mathrm{rel}},E)
  \simeq C^\bullet(\mathfrak a,\mathfrak h;\operatorname{Hom}_{\mathbb C}(U,E)),
$$
where $\mathfrak a$ acts on $\operatorname{Hom}_{\mathbb C}(U,E)$ by negative precomposition.

**Proof plan.**

1. By the universal properties of the exterior and tensor powers, annihilating the first family of relations is equivalent to horizontality. Annihilating the diagonal action is equivalent to $\mathfrak h$-invariance. This gives the degreewise isomorphism.
2. For the quotient map in degree $n$, evaluation gives a relative cochain. Its differential is relative by the Cartan formula. The boundary–cochain evaluation identity therefore shows that the boundary maps the relations in degree $n+1$ into those in degree $n$. The square of the descended boundary vanishes because the absolute boundary squares to zero. The same evaluation identity gives compatibility with the differentials. $\square$

**Scope.** The quotient imposes relative Lie algebra relations. Applying this complex to algebraic cohomological induction also requires the rational compact action. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
