---
id: classical_fpp.lie_chain_cartan
title: The Cartan identity for exterior chains
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.lie_chain_boundary
- classical_fpp.relative_lie_chain
- classical_fpp.relative_lie_cohomology
source:
  spans:
  - artifact: proof-classicalfpp-cartanboundary
    locator: line 38, ClassicalFPP.LieCochain.boundary_chainInsertion
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CartanBoundary
  declarations:
  - ClassicalFPP.LieCochain.boundary_chainInsertion_zero
  - ClassicalFPP.LieCochain.boundary_chainInsertion
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Cartan identity for exterior chains

**Statement.** Let $W$ be a complex vector space with a skew bilinear bracket $b$, and let $U$ be a complex vector space with a linear action $\rho\colon W\to\operatorname{End}_{\mathbb C}(U)$. On $\bigwedge^\bullet W\otimes U$, let $\partial$ be the boundary obtained by transposing the cochain differential for the negative dual action of $\rho$. Let $\epsilon_x$ prepend $x$ to the exterior factor. Let $D_x$ act by $b(x,-)$ on each exterior factor and by $\rho(x)$ on $U$. Then
$$
\partial\epsilon_x+\epsilon_x\partial=-D_x,
$$
where $\partial$ is zero on chains of degree zero. Only skew-symmetry of $b$ is required.

**Proof plan.**

1. Under evaluation on exterior chains, precomposition by $\partial$ is the Chevalley–Eilenberg differential for the negative dual coefficient action. Precomposition by $\epsilon_x$ is insertion of $x$ in a cochain, and precomposition by $D_x$ is the negative Lie derivative.
2. Apply the cochain Cartan formula and use injectivity of evaluation on exterior chains. The degree-zero Cartan formula gives the degree-zero assertion. $\square$

**Scope.** The chain Cartan identity gives the boundary of an exterior chain with one argument prepended. It is used to compare the complementary-degree differentials. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
