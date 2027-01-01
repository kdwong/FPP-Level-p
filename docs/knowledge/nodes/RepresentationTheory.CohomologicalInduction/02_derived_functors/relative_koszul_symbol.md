---
id: classical_fpp.relative_koszul_symbol
title: Koszul formula for the leading relative enveloping boundary
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_enveloping_filtration
- classical_fpp.relative_chain_coordinates
- classical_fpp.filtered_exactness
- classical_fpp.relative_pbw_balancing
source:
  spans:
  - artifact: proof-classicalfpp-relativegradedboundary
    locator: line 93, ClassicalFPP.LieCochain.relativeEnvelopingGradedBoundary_monomial
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RelativeKoszulSymbol
  - ClassicalFPP.FinsuppFilteredGraded
  - ClassicalFPP.RelativeGradedBoundary
  declarations:
  - ClassicalFPP.LieCochain.envelopingBoundary_sub_koszul_mem
  - ClassicalFPP.LieCochain.relativeEnvelopingBoundary_sub_koszul_mem
  - ClassicalFPP.filtrationSuccessorCongr
  - ClassicalFPP.finsuppDegreeQuotientEquiv
  - ClassicalFPP.LieCochain.relativeEnvelopingDegreeEquiv
  - ClassicalFPP.LieCochain.relativeEnvelopingGradedBoundary_monomial
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Koszul formula for the leading relative enveloping boundary

**Statement.** Fix an ordered family $(x_i)_{i\in I}$ in $\mathfrak a$, and write $m_\alpha$ for its ordered monomial with exponent vector $\alpha$. In relative chain degree $n+1$, let $z$ be the class represented by $(x_{i_0}\wedge\cdots\wedge x_{i_n})\otimes m_\alpha$. Then
```math
\partial z-\sum_{j=0}^{n}(-1)^j
  [(x_{i_0}\wedge\cdots\wedge\widehat{x_{i_j}}\wedge\cdots\wedge x_{i_n})\otimes m_{\alpha+e_{i_j}}]
```
has coefficient filtration degree at most $|\alpha|$. Here $e_i$ is the exponent vector with coordinate $1$ at $i$ and zero elsewhere. For any degree function on the indices of a direct sum, projection to degree $p+1$ identifies the quotient of the terms of degrees at most $p+1$ by the terms of degrees at most $p$ with the degree-$p+1$ summand.

**Proof plan.**

1. In the coefficient-action term of the Chevalley–Eilenberg boundary, removing the $j$th vector multiplies the enveloping coefficient on the right by $x_{i_j}$, with sign $(-1)^j$. The ordered monomial product differs from $m_{\alpha+e_{i_j}}$ by an element of filtration degree at most $|\alpha|$.
2. Each bracket term leaves the coefficient degree unchanged. The resulting bound passes through the projection to relative chains.
3. For the filtration of a direct sum, projection to degree $p+1$ is surjective on that component and has kernel exactly the summands of lower degree. The first isomorphism theorem gives the stated identification. $\square$

**Scope.** For the filtration by coefficient degree plus exterior degree, the relative graded term in total degree $p+1$ is the direct sum of quotient exterior powers at indices of that total degree. The induced differential on each ordered monomial generator is given by the displayed alternating sum in these homogeneous coordinates.
