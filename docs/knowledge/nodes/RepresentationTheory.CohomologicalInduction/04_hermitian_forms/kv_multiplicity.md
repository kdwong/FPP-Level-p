---
id: classical_fpp.kv_multiplicity
title: The Hermitian form on compact multiplicities
kind: theorem
status: proved
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.kv_selection
source:
  spans:
  - artifact: classical-fpp-70
    locator: §2.2, p. 4, Theorem 2.3
lean:
  repository: fpp
  modules:
  - SharedGK.MultiplicitySpaces.HomMultiplicity
  - SharedGK.MultiplicitySpaces.MultiplicityDimension
  - SharedGK.MultiplicitySpaces.MultiplicitySpaces
  - SharedGK.MultiplicitySpaces.LeftMultiplicitySignatures
  declarations:
  - ClassicalFPP.ABPTV.exists_multiplicityForm
  - ClassicalFPP.ABPTV.compact_signature_dimension
  - ClassicalFPP.ABPTV.exists_copy_equiv
  - ClassicalFPP.ABPTV.compactCopiesIso_inertia
  - ClassicalFPP.ABPTV.selectedLeftWithMultiplicities
---

# The Hermitian form on compact multiplicities

For a finite-dimensional irreducible compact type $U$, a positive invariant form on $U$ gives the factor on $\operatorname{Hom}_K(U,X)$ by evaluation. For a nondegenerate invariant form on an admissible module the sum of the two indices is the dimension of this Hom space. The comparisons for a selected layer are made on the compact copies lying in that layer.

**Proof.** Compact evaluation identifies the isotypic component with the tensor product of $U$ and its space of copies. Restrict the comparison to a definite subspace of the latter. Preservation of the form implies injectivity on that subspace. Taking maximal definite subspaces gives the two index inequalities. $\square$

## Lean verification

[`exists_multiplicityForm`](../../../../../lean/SharedGK/MultiplicitySpaces/HomMultiplicity.lean#L31) · [`compact_signature_dimension`](../../../../../lean/SharedGK/MultiplicitySpaces/MultiplicityDimension.lean#L24) · [`exists_copy_equiv`](../../../../../lean/SharedGK/MultiplicitySpaces/MultiplicitySpaces.lean#L51) · [`compactCopiesIso_inertia`](../../../../../lean/SharedGK/MultiplicitySpaces/MultiplicitySpaces.lean#L108) · [`selectedLeftWithMultiplicities`](../../../../../lean/SharedGK/MultiplicitySpaces/LeftMultiplicitySignatures.lean#L156)
