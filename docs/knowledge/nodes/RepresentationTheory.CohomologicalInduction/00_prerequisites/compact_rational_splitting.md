---
id: classical_fpp.compact_rational_splitting
title: Rational splitting by a normalized Hopf integral
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_hecke_integral
- classical_fpp.rational_point_separation
- classical_fpp.algebraic_hc_subquotients
source:
  spans:
  - artifact: proof-classicalfpp-compacthomaveraging
    locator: line 246, ClassicalFPP.CompactHecke.isLinearlyReductive_of_coalgebra_decomposition
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactHomAveraging
  declarations:
  - ClassicalFPP.CompactHecke.averageLinearMap_colinear
  - ClassicalFPP.CompactHecke.averageLinearMap_intertwines
  - ClassicalFPP.CompactHecke.averageLinearMap_lift
  - ClassicalFPP.CompactHecke.exists_colinear_section
  - ClassicalFPP.CompactHecke.isLinearlyReductive_of_normalizedIntegral
  - ClassicalFPP.CompactHecke.isLinearlyReductive_of_coalgebra_decomposition
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational splitting by a normalized Hopf integral

**Statement.** Let $C$ be a commutative Hopf algebra over $\mathbb C$ whose complex points separate it. A normalized left integral is a linear functional $\lambda$ on $C$ such that $f*\lambda=f(1)\lambda$ for every linear functional $f$ and $\lambda(1)=1$, where $*$ denotes convolution. If $C$ admits such an integral, every surjection of right $C$-comodules has a colinear section. In particular, an internal direct sum decomposition into subcoalgebras with trivial summand $\mathbb C\,1$ implies linear reductivity.

**Proof plan.**

1. For a linear map $s$ and vector $v$, the expression $q\mapsto q\,s(q^{-1}v)$ is represented by a tensor in the target vector space tensored with $C$. The tensor is formed by composing the two coactions and multiplying the coefficient factors, with the antipode applied to the coefficient of the input coaction.
2. Applying $\lambda$ to the coefficient factor averages $s$. Left invariance of $\lambda$ gives invariance under the change of variable $q\mapsto p^{-1}q$ for each point $p$. Thus the averaged map commutes with the action of all points and is colinear by separation.
3. If $s$ is a linear section of a colinear surjection, composing the orbit tensor with that surjection yields $v\otimes1$. Normalization shows that the averaged map is still a section. The integral on the trivial subcoalgebra, extended by zero, gives the last assertion. $\square$

**Scope.** The splitting holds for arbitrary rational comodules over the given Hopf algebra. [Januszewski, §2.1](https://arxiv.org/pdf/1604.04253)

**Lemma.** Let $A,V,W,Z$ be rational comodules over $C$, and let $s:A\to\operatorname{End}_{\mathbb C}(V)$ and $t:A\to\operatorname{End}_{\mathbb C}(W)$ be linear maps. Suppose that $p(s(x)v)=s(px)(pv)$ and $p(t(x)w)=t(px)(pw)$ for every complex point $p$ of $C$. If a linear map $f:V\to W$ intertwines $s(x)$ and $t(x)$ for every $x$, then its average intertwines them. If $\pi:W\to Z$ and $g:V\to Z$ are colinear and $\pi f=g$, the average of $f$ also satisfies $\pi\overline{f}=g$.

**Proof.** Each conjugate $p f p^{-1}$ intertwines the two actions by covariance. The point evaluations therefore give the intertwining equation for the conjugation orbit tensor itself, since the points separate $C$. Applying the integral gives the first assertion. For the second assertion, colinearity gives $\pi(p f p^{-1})=g$ at every point, so the orbit tensor after composing with $\pi$ is constant. The integral takes this tensor to $g$ by normalization. $\square$
