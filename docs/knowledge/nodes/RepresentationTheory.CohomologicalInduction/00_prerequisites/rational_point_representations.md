---
id: classical_fpp.rational_point_representations
title: Rational representations, complex points and Schur's lemma
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.rational_point_separation
source:
  spans:
  - artifact: proof-classicalfpp-pointrepresentation
    locator: line 90, ClassicalFPP.RationalComodule.simple_endomorphism_scalar
lean:
  repository: fpp
  modules:
  - ClassicalFPP.PointRepresentation
  declarations:
  - ClassicalFPP.RationalComodule.pointRepresentation
  - ClassicalFPP.RationalComodule.pointHomEquiv
  - ClassicalFPP.RationalComodule.pointSubrepresentationOrderIso
  - ClassicalFPP.RationalComodule.pointRepresentation_irreducible
  - ClassicalFPP.RationalComodule.point_simpleSubmodule_finite
  - ClassicalFPP.RationalComodule.simple_endomorphism_scalar
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational representations, complex points and Schur's lemma

**Statement.** Let $B$ be a commutative Hopf algebra over $\mathbb C$ whose complex points separate its elements. Write $G=\operatorname{Hom}_{\mathbb C\text{-alg}}(B,\mathbb C)$, with convolution as group multiplication. Evaluation of a right $B$-coaction defines a representation of $G$. A linear map is colinear if and only if it intertwines these representations, and a subspace is a subcomodule if and only if it is $G$-invariant. Every simple subrepresentation of such a $G$-representation is finite-dimensional. Every endomorphism of a finite-dimensional simple $B$-comodule is a complex scalar.

**Proof plan.**

1. The Hopf identities give the evaluated group action. Point separation detects equality of coactions and invariance of a subspace, giving the intertwining equivalence and the order isomorphism on subrepresentations.
2. Simplicity is preserved by the order isomorphisms between subcomodules, subrepresentations and group-algebra submodules. The existing finiteness theorem for simple comodules proves finite-dimensionality. Apply Mathlib's complex Schur lemma through the intertwining equivalence. $\square$

**Scope.** No connectedness or reductivity assumption is imposed. The point-separation hypothesis holds for reduced complex algebras of finite type by the preceding separation theorem.
