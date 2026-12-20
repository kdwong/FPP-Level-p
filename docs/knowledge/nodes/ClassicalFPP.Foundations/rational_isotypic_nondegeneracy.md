---
id: classical_fpp.rational_isotypic_nondegeneracy
title: Nondegeneracy on full rational isotypic spaces
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.compact_positive_forms
- classical_fpp.compact_points_integral
- classical_fpp.rational_semisimplicity
- classical_fpp.orthogonal_hermitian_restriction
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 3, Definition 2.1 and the normalization in Hypothesis 2.2
lean:
  repository: fpp
  modules:
  - ClassicalFPP.IsotypicRestriction
  - ClassicalFPP.RationalCompactForms
  declarations:
  - ClassicalFPP.intertwiner_eq_zero_of_disjoint_isotypic
  - ClassicalFPP.disjoint_isotypic_pairing_zero
  - ClassicalFPP.isotypic_nondegenerate_of_positive_reference
  - ClassicalFPP.CompactType.isotypic_nondegenerate_of_compactPoints
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nondegeneracy on full rational isotypic spaces

**Statement.** Let $V$ be a semisimple complex $K$-module, let $F$ be an irreducible finite-dimensional $K$-module admitting a positive definite invariant Hermitian form, and let $V[F]$ be the full $F$-isotypic subspace. For every invariant Hermitian form $b$,
$$
\operatorname{rad}(b)=0\quad\Longrightarrow\quad\operatorname{rad}(b|_{V[F]})=0 .
$$
This applies to every rational compact type when compact points separate the coordinate algebra and its coordinate functions are continuous.

**Proof plan.**

1. Choose a complementary subrepresentation $C$ to the full $F$-isotypic space. A nonzero map $C\to F$ is surjective by irreducibility and splits by semisimplicity. Its section would give a copy of $F$ in $C$, contrary to disjointness. Thus every such map is zero.
2. The Riesz correspondence makes $C$ orthogonal to every copy of $F$, hence to the full isotypic space. Nondegeneracy on $V$ implies nondegeneracy on this orthogonal summand.
3. For rational representations, Haar integration gives linear reductivity; restriction to separating points preserves complete reducibility and full isotypic spaces. $\square$

**Scope.** No finite multiplicity assumption is required. The assertion concerns the full isotypic space, rather than an individual irreducible subspace.
