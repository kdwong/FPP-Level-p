---
id: classical_fpp.lie_chain_boundary
title: The exterior Chevalley–Eilenberg boundary and evaluation on cochains
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.relative_lie_cohomology
source:
  spans:
  - artifact: proof-classicalfpp-liechainboundary
    locator: line 122, ClassicalFPP.LieCochain.boundary_square_zero
lean:
  repository: fpp
  modules:
  - ClassicalFPP.LieChainBoundary
  declarations:
  - ClassicalFPP.LieCochain.chainHomEquiv
  - ClassicalFPP.LieCochain.boundary
  - ClassicalFPP.LieCochain.boundary_apply
  - ClassicalFPP.LieCochain.cochainOfMap_boundary
  - ClassicalFPP.LieCochain.boundary_square_zero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The exterior Chevalley–Eilenberg boundary and evaluation on cochains

**Statement.** Let $\mathfrak a$ be a complex Lie algebra and $U$ an $\mathfrak a$-module with action $\rho$. Set $C_n=\bigwedge^n\mathfrak a\otimes U$. For any vector space $E$, give $\operatorname{Hom}_{\mathbb C}(U,E)$ the action $(x\cdot g)(u)=-g(\rho(x)u)$. For a linear map $F:C_n\to E$, let $f_F$ be the alternating map given by
$$
f_F(x_1,\ldots,x_n)(u)=F((x_1\wedge\cdots\wedge x_n)\otimes u).
$$
The assignment $F\mapsto f_F$ is a linear isomorphism. The Chevalley–Eilenberg boundary $\partial:C_{n+1}\to C_n$ satisfies $f_{F\circ\partial}=d f_F$ and $\partial^2=0$.

**Proof plan.**

1. The universal properties of exterior and tensor powers give the linear isomorphism. Apply the cochain differential to $f_{\operatorname{id}_{C_n}}$ to obtain the boundary.
2. Postcomposition by $F$ intertwines the negative precomposition actions on the coefficients, so naturality gives $f_{F\circ\partial}=d f_F$. Applying this twice to the identity and using $d^2=0$ proves $\partial^2=0$. $\square$

**Scope.** This is the boundary before taking coinvariants for the smaller compact group. The relative Lie algebra quotient and its evaluation against relative cochains are established separately. The comparison in complementary degrees also requires the rational compact action. [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253)
