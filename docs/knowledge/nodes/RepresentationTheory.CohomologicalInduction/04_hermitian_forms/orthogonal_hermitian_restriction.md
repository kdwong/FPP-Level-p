---
id: classical_fpp.orthogonal_hermitian_restriction
title: Nondegenerate orthogonal summands and real rescaling
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.first_level_core
source:
  spans:
  - artifact: proof-classicalfpp-hermitianrestriction
    locator: line 132, ClassicalFPP.positive_after_real_rescaling_on
lean:
  repository: fpp
  modules:
  - ClassicalFPP.HermitianRestriction
  declarations:
  - ClassicalFPP.isotypic_nondegenerate
  - ClassicalFPP.orthogonal_sum_nondegenerate
  - ClassicalFPP.positive_of_nonnegative
  - ClassicalFPP.positive_after_real_rescaling_on
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nondegenerate orthogonal summands and real rescaling

**Statement.** Let $b$ be a nondegenerate Hermitian form on a complex vector space $V$, and suppose $V=\sum_{i\in I}S_i$ with $S_i\perp S_j$ for $i\ne j$. Then
$$
\operatorname{rad}(b|_{\sum_{i\in J}S_i})=0\qquad(J\subseteq I).
$$
For any subspace $W$ with nondegenerate restriction, if $b|_W$ takes no pair of opposite signs, then $cb|_W$ is positive definite for some $c\in\mathbb R^\times$.

**Proof plan.**

1. A vector in the radical of $b|_W$ is orthogonal to the selected summands by hypothesis and to every remaining summand by orthogonality. Exhaustion and nondegeneracy give zero.
2. A null vector of a nonnegative real symmetric form lies in its radical: apply the quadratic discriminant inequality to $b(v+tw,v+tw)$. Apply this to the real part of the Hermitian form and also to $iw$. Thus a nonnegative nondegenerate Hermitian form is positive definite. Failure of indefiniteness makes either $b|_W$ or $-b|_W$ nonnegative. $\square$

**Scope.** No finite-dimensionality assumption is needed. Applying the result to compact types requires the isotypic decomposition and Schur orthogonality; these hypotheses are explicit.
