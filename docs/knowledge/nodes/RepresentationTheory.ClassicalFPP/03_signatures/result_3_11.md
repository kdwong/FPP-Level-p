---
id: classical_fpp.result_3_11
title: Lemma 3.11 — Changes of order at equal exponents
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_3_10
- classical_fpp.orthogonal_hermitian_restriction
- classical_fpp.section_three_reordering_specialization
- classical_fpp.section_three_compact_sorting
- classical_fpp.section_three_sorting_specialization
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 17, Lemma 3.11
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.Lemma311
  - ClassicalFPP.SectionThreeSelectedSorting
  - ClassicalFPP.SectionThreeSortingSpecialization
  declarations:
  - ClassicalFPP.SectionThree.lemma311
  - ClassicalFPP.SectionThree.selected_sorting_isotypic_isometry
  - ClassicalFPP.SectionThree.selected_sorting_at_equality_of_affine_compact_families
---

# 3.11 — Changes of order at equal exponents

**Statement.** Let $`S,S'`$ be two orders of the same data, each containing $`U`$ once. Let $`J,J'`$ be the Hermitian constituents containing $`U`$. Suppose the normalized change of parabolic and its inverse preserve the selected summands and are regular and invertible on $`U,\tau`$, including at equal exponents. When the forms agree on $`U`$, the multiplicities and both signature indices at $`\tau`$ agree.

**Proof.** Take a finite list of projected enveloping-algebra translates of $`U`$ spanning both $`\tau`$-spaces. Invariance moves the first operator to the second variable. Projection back to $`U`$ and normalization then identify the Gram matrices. Their common radical is exactly the space of relations in either quotient by nondegeneracy on the full isotypic space. $`\square`$

## Lean verification

The isometry concerns the selected spaces. Regularity and invertibility at equal parameters are retained as hypotheses.

**Lean.** [`lemma311`](../../../../../lean/AlgebraicFPP/Lemma311.lean#L41) · [`selected_sorting_isotypic_isometry`](../../../../../lean/ClassicalFPP/SectionThreeSelectedSorting.lean#L159) · [`selected_sorting_at_equality_of_affine_compact_families`](../../../../../lean/ClassicalFPP/SectionThreeSortingSpecialization.lean#L234)
