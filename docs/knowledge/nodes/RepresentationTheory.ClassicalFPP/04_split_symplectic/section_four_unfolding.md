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
  verdict: The compact tensor rule gives the raised, lowered and directional neighbours. The comparison at all occupied content levels uses the complete rows, the determinant twist and the bottom-layer correspondence. See the application in Lemma 4.2.
---

# Unfolding the two compact rows

A change on the folded unitary rows is tested on the complete rows. Restoring signs gives the symmetric-square or dual symmetric-square change for the ambient compact group. The proof uses the boundary inequalities and the determinant twist.

## Lean verification

[`original_lemma42_all_content_levels`](../../../../../lean/ClassicalFPP/SectionFourCoarseLemma42.lean#L199) · [`matrixLowerCartanAction_basis`](../../../../../lean/ClassicalFPP/SectionFourMatrixLowerTrace.lean#L22) · [`matrixLowerCartanAction_val`](../../../../../lean/ClassicalFPP/SectionFourMatrixLowerTrace.lean#L28) · [`originalNativeDeterminant_compact_value`](../../../../../lean/ClassicalFPP/SectionFourOriginalFoldedTypes.lean#L84) · [`originalNativeDeterminant_highestWeight`](../../../../../lean/ClassicalFPP/SectionFourOriginalFoldedTypes.lean#L97)

[Detailed supporting calculations in the previous edition](https://github.com/kdwong/FPP-Level-p/blob/a154e110e38b134a0390572b1a9e6cd74979d71c/docs/knowledge/nodes/ClassicalFPP.Foundations/section_four_unfolding.md)
