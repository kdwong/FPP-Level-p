---
id: classical_fpp.compact_positive_forms
title: Positive compact forms and rational Schur orthogonality
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.separating_point_restriction
- classical_fpp.rational_isotypic_evaluation
source:
  spans:
  - artifact: proof-classicalfpp-rationalcompactforms
    locator: line 74, ClassicalFPP.CompactType.isotypic_orthogonal_of_compactPoints
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactHermitian
  - ClassicalFPP.CompactOrthogonality
  - ClassicalFPP.RationalCompactForms
  declarations:
  - ClassicalFPP.averagedHermitianForm
  - ClassicalFPP.averagedHermitianForm_symm
  - ClassicalFPP.averagedHermitianForm_invariant
  - ClassicalFPP.averagedHermitianForm_positive
  - ClassicalFPP.pairingIntertwiner
  - ClassicalFPP.isotypic_orthogonal_of_positive_reference
  - ClassicalFPP.RationalComodule.exists_positive_invariant_form_of_compactPoints
  - ClassicalFPP.CompactType.isotypic_orthogonal_of_compactPoints
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Positive compact forms and rational Schur orthogonality

**Statement.** Every finite-dimensional continuous complex representation of a compact Hausdorff group admits a positive definite invariant Hermitian form. Let $B$ be a commutative complex Hopf algebra with a compact group of points whose coordinate functions are continuous. Then every finite-dimensional rational representation of $B$ admits such a form. If these points also separate $B$, every invariant sesquilinear form on a rational representation vanishes between the full isotypic spaces of inequivalent irreducible rational compact types, at arbitrary multiplicity.

**Proof plan.**

1. Average any positive Hermitian form against normalized Haar measure. The integral is Hermitian, invariant, and positive definite.
2. The Riesz correspondence identifies an invariant pairing with an intertwining map into a finite-dimensional unitary representation. Schur's lemma makes this map zero for inequivalent types. Tensor evaluation extends vanishing to the full isotypic spaces.
3. Apply the equivalence between rational intertwining maps and intertwining maps on the separating compact points. $\square$

**Scope.** The invariant ambient sesquilinear form need not be positive or nondegenerate. All components and all multiplicities are included. The compact-point hypotheses still require verification for each concrete coordinate algebra.
