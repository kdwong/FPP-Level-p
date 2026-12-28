---
id: classical_fpp.compact_type_exhaustion
title: Occurrence and exhaustion by rational compact types
kind: theorem
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.rational_level_def
- classical_fpp.rational_compact_multiplicity
- classical_fpp.algebraic_hc_subquotients
source:
  spans:
  - artifact: proof-classicalfpp-rationalisotypicexhaustion
    locator: line 35, ClassicalFPP.CompactType.iSup_isotypic_eq_top
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalComoduleProduct
  - ClassicalFPP.CompactTypeExistence
  - ClassicalFPP.RationalIsotypicExhaustion
  declarations:
  - ClassicalFPP.RationalComodule.transport
  - ClassicalFPP.RationalComodule.transportHom
  - ClassicalFPP.exists_occurring_compactType
  - ClassicalFPP.CompactType.isotypic_nontrivial_of_occurs
  - ClassicalFPP.CompactType.isotypicComodule
  - ClassicalFPP.CompactType.isotypicComodule_toSubmodule
  - ClassicalFPP.CompactType.iSup_isotypic_eq_top
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Occurrence and exhaustion by rational compact types

**Statement.** Every nonzero rational representation contains an irreducible rational representation on some coordinate vector space $\mathbb C^n$. If the coordinate Hopf algebra is linearly reductive, the full isotypic spaces of these actual compact types span every rational representation, including one of infinite dimension.

**Proof plan.**

1. Apply the existing atomicity theorem for the lattice of subcomodules. A simple subcomodule is finite-dimensional. Transfer its coaction along a basis isomorphism with $\mathbb C^n$.
2. The sum of all full isotypic spaces is rational. If its quotient were nonzero, the quotient would contain a compact type. Exactness of compact multiplicities lifts that occurrence to the original representation, contradicting the definition of the sum. $\square$

**Scope.** Occurrence requires neither linear reductivity nor separation by points. Exhaustion requires linear reductivity. Equivalent labels are allowed; no assertion of independence for the unquotiented set of labels is made.
