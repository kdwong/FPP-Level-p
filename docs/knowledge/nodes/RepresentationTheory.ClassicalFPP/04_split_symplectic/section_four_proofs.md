---
id: classical_fpp.section_four_proofs
title: Central weights and the real line factors
kind: theorem
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.symplectic_spectral_gap
source:
  spans:
  - artifact: classical-fpp-70
    locator: §4, pp. 20–31
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourContents
  - ClassicalFPP.SectionFourPlateauBlocks
  - ClassicalFPP.SectionFourZeroFactorLowest
  - ClassicalFPP.SectionFourSelectedZeroFactor
  - ClassicalFPP.SectionFourTwoLineFamily
  declarations:
  - ClassicalFPP.SectionFour.compactParameter_iff_signedContent
  - ClassicalFPP.SectionFour.existsUnique_compactParameter
  - ClassicalFPP.SectionFour.plateau_normal_form
  - ClassicalFPP.SectionFour.exists_plateau_normal_form
  - ClassicalFPP.SectionFour.originalContent_zeroFactor_lowest
  - ClassicalFPP.SectionFour.originalContentSelectedZero_factors_exist
  - ClassicalFPP.SectionFour.twoLine_even_regular_and_bijective
  - ClassicalFPP.SectionFour.twoLine_odd_regular_and_bijective
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  verdict: Lemma 4.1 and the stated compact-weight and numerical assertions are proved. The representation-theoretic conclusions of the other numbered results are not asserted here.
---

# Central weights and the real line factors

The signed projection and the plateau calculation determine the compact weight. The comparison of the two possible parities on real lines controls the line exchanges.

## Lean verification

[`compactParameter_iff_signedContent`](../../../../../lean/ClassicalFPP/SectionFourContents.lean#L62) · [`existsUnique_compactParameter`](../../../../../lean/ClassicalFPP/SectionFourContents.lean#L123) · [`plateau_normal_form`](../../../../../lean/ClassicalFPP/SectionFourPlateauBlocks.lean#L126) · [`exists_plateau_normal_form`](../../../../../lean/ClassicalFPP/SectionFourPlateauBlocks.lean#L135) · [`originalContent_zeroFactor_lowest`](../../../../../lean/ClassicalFPP/SectionFourZeroFactorLowest.lean#L212) · [`originalContentSelectedZero_factors_exist`](../../../../../lean/ClassicalFPP/SectionFourSelectedZeroFactor.lean#L44) · [`twoLine_even_regular_and_bijective`](../../../../../lean/ClassicalFPP/SectionFourTwoLineFamily.lean#L112) · [`twoLine_odd_regular_and_bijective`](../../../../../lean/ClassicalFPP/SectionFourTwoLineFamily.lean#L119)

[Detailed supporting calculations in the previous edition](https://github.com/kdwong/FPP-Level-p/blob/a154e110e38b134a0390572b1a9e6cd74979d71c/docs/knowledge/nodes/ClassicalFPP.Foundations/section_four_proofs.md)
