---
id: classical_fpp.section_six_proofs
title: Orthogonal contents and residual rows
kind: theorem
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.symplectic_spectral_gap
- classical_fpp.section_five_proofs
- classical_fpp.lorentz_root_space
source:
  spans:
  - artifact: classical-fpp-70
    locator: §6, pp. 38–46
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionSixLemma61
  - ClassicalFPP.SectionSixLemma63
  - ClassicalFPP.SectionSixCompactReciprocity
  - ClassicalFPP.SectionSixOriginalLeviRepresentation
  - ClassicalFPP.SectionSixGap
  declarations:
  - ClassicalFPP.SectionSix.lemma61_contents
  - ClassicalFPP.SectionSix.lemma63_coordinates
  - ClassicalFPP.SectionSix.lemma63_multiplicity
  - ClassicalFPP.SectionSix.signatureOriginalLeviProductModule
  - ClassicalFPP.SectionSix.signatureOriginalLeviProductPair
  - ClassicalFPP.SectionSix.typeB_residual_difference
  - ClassicalFPP.SectionSix.typeD_residual_difference
---

# Orthogonal contents and residual rows

The orthogonal calculation must accommodate either sign of the last even coordinate. Complete blocks determine the residual rows. The multiplicity assertion requires at least one real line.

## Lean verification

[`lemma61_contents`](../../../../../lean/ClassicalFPP/SectionSixLemma61.lean#L35) · [`lemma63_coordinates`](../../../../../lean/ClassicalFPP/SectionSixLemma63.lean#L75) · [`lemma63_multiplicity`](../../../../../lean/ClassicalFPP/SectionSixCompactReciprocity.lean#L91) · [`signatureOriginalLeviProductModule`](../../../../../lean/ClassicalFPP/SectionSixOriginalLeviRepresentation.lean#L37) · [`signatureOriginalLeviProductPair`](../../../../../lean/ClassicalFPP/SectionSixOriginalLeviRepresentation.lean#L34) · [`typeB_residual_difference`](../../../../../lean/ClassicalFPP/SectionSixGap.lean#L94) · [`typeD_residual_difference`](../../../../../lean/ClassicalFPP/SectionSixGap.lean#L107)

[Detailed supporting calculations in the previous edition](https://github.com/kdwong/FPP-Level-p/blob/a154e110e38b134a0390572b1a9e6cd74979d71c/docs/knowledge/nodes/ClassicalFPP.Foundations/section_six_proofs.md)
