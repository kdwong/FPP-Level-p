---
id: classical_fpp.central_descent_core
title: Descent of representations and intertwining maps through a quotient
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses: []
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 30, Lemma 10.1, inflation and finite central descent
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CentralDescent
  declarations:
  - ClassicalFPP.centralKernel_descent
  - ClassicalFPP.inflationHomEquiv
  - ClassicalFPP.invariant_subspace_inflation_iff
  - ClassicalFPP.hermitian_invariance_inflation_iff
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Descent of representations and intertwining maps through a quotient

**Statement.** Let $\pi:G\to H$ be a surjective homomorphism with kernel $D$, and let $\rho:G\to\operatorname{GL}(V)$ be a representation. Then
$$
D\subseteq\ker\rho\ \Longleftrightarrow\
\exists!\,\bar\rho:H\to\operatorname{GL}(V),\quad \rho=\bar\rho\circ\pi .
$$
For $H$-modules $X,Y$, inflation identifies $\operatorname{Hom}_H(X,Y)$ with $\operatorname{Hom}_G(\pi^*X,\pi^*Y)$. A subspace or a Hermitian form on $X$ is $H$-invariant precisely when it is $G$-invariant on $\pi^*X$.

**Proof plan.**

1. Apply the universal property of the quotient to the homomorphism $G\to\operatorname{End}(V)$. Surjectivity proves uniqueness and identifies the conditions for an intertwining map, an invariant subspace, or an invariant form. $\square$

**Scope.** The group assertion holds for every normal subgroup. Rational descent for algebraic group representations and compatibility with the infinitesimal action remain separate requirements for algebraic Harish–Chandra pairs.
