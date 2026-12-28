---
id: classical_fpp.section_four_unfolding
title: Unfolding the two compact rows
kind: theorem
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.section_four_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 21, Lemma 4.2
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourCoarseLemma42
  - ClassicalFPP.SectionFourMatrixLowerTrace
  - ClassicalFPP.SectionFourOriginalFoldedTypes
  declarations:
  - ClassicalFPP.SectionFour.original_lemma42_all_content_levels
  - ClassicalFPP.SectionFour.matrixLowerCartanAction_basis
  - ClassicalFPP.SectionFour.matrixLowerCartanAction_val
  - ClassicalFPP.SectionFour.originalNativeDeterminant_compact_value
  - ClassicalFPP.SectionFour.originalNativeDeterminant_highestWeight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  verdict: The full general matrix tensor-occurrence theorem is proved from the actual dual simple-root-power presentation and the highest-vector intertwiner. The original rational compact comparison is proved; the exact OriginalRationalTensorOccurrenceStatement and the original raised, lowered and directional neighbours now follow with no additional multiplicity or equivariance hypothesis. The signature and lowest-type correspondence are Theorem 2.3. Full 4.2 still requires transfer of a witness on the actual unitary factor Y of the selected determinant twist to its full original Levi via the constructed pair product, and the permitted reversal application. A newly assumed isomorphism with an independently selected standard representation cannot replace that actual factor step. Only full numbered 4.1 and 4.6 are complete.
---

# Unfolding the two compact rows

A change on the folded unitary rows is tested on the complete rows. Restoring signs gives the symmetric-square or dual symmetric-square change for the ambient compact group. The proof uses the boundary inequalities and the determinant twist.

## Lean verification

[`original_lemma42_all_content_levels`](../../../../../lean/ClassicalFPP/SectionFourCoarseLemma42.lean#L177) · [`matrixLowerCartanAction_basis`](../../../../../lean/ClassicalFPP/SectionFourMatrixLowerTrace.lean#L22) · [`matrixLowerCartanAction_val`](../../../../../lean/ClassicalFPP/SectionFourMatrixLowerTrace.lean#L28) · [`originalNativeDeterminant_compact_value`](../../../../../lean/ClassicalFPP/SectionFourOriginalFoldedTypes.lean#L84) · [`originalNativeDeterminant_highestWeight`](../../../../../lean/ClassicalFPP/SectionFourOriginalFoldedTypes.lean#L97)

[Detailed supporting calculations in the previous edition](https://github.com/kdwong/FPP-Level-p/blob/a154e110e38b134a0390572b1a9e6cd74979d71c/docs/knowledge/nodes/ClassicalFPP.Foundations/section_four_unfolding.md)
