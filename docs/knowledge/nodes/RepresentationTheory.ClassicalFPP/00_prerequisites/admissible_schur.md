---
id: classical_fpp.admissible_schur
title: The algebraic Schur lemma for admissible Harish–Chandra modules
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.compact_type_exhaustion
- classical_fpp.rational_isotypic_evaluation
- classical_fpp.hc_module_def
source:
  spans:
  - artifact: source-admissible-schur
    locator: line 55, ClassicalFPP.ABPTV.endomorphism_scalar
lean:
  repository: fpp
  modules:
  - ClassicalFPP.AdmissibleSchur
  - AlgebraicFPP.HCAdmissibleSchur
  declarations:
  - ClassicalFPP.CompactType.map_isotypic_le
  - ClassicalFPP.ABPTV.endomorphism_scalar_of_occurring_type
  - ClassicalFPP.ABPTV.endomorphism_scalar
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The algebraic Schur lemma for admissible Harish–Chandra modules

**Statement.** Suppose the complex points separate the compact coordinate algebra. Every endomorphism of an irreducible admissible algebraic Harish–Chandra module is a complex scalar multiple of the identity.

**Proof plan.**

1. Choose an occurring rational compact type. Its full isotypic space is nonzero and finite-dimensional by admissibility, and every rational endomorphism preserves this space.
2. The restricted endomorphism has an eigenvalue over $\mathbb C$. The corresponding eigenspace in the whole representation is a nonzero rational Lie-stable subspace. Irreducibility makes this eigenspace the whole representation. $\square$

**Scope.** The assertion uses simultaneous rational compact and Lie equivariance, with the original Harish–Chandra irreducibility predicate. No finite-dimensionality of the ambient module or compact connectedness assumption is imposed.
