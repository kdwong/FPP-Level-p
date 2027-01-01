---
id: classical_fpp.result_3_5
title: Lemma 3.5 — The terminal inequalities in types B and D
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_2
- classical_fpp.result_2_3
- classical_fpp.result_3_1
- classical_fpp.weak_range_core
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 15, Lemma 3.5
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.LeftTerminalChains
  - ClassicalFPP.SectionThreeTerminalTransfer
  - ClassicalFPP.SectionThreeTerminalRange
  - ClassicalFPP.SectionThreeSelectedRealization
  - AlgebraicFPP.Lemma35
  declarations:
  - ClassicalFPP.ABPTV.ClassicalSelection.lemma35_B_of_transfer
  - ClassicalFPP.ABPTV.ClassicalSelection.lemma35_D_of_transfer
  - ClassicalFPP.UnitaryMatrixCoordinates.terminal_typeB_positive_of_bottom_layer_transfer
  - ClassicalFPP.UnitaryMatrixCoordinates.terminal_typeD_positive_of_bottom_layer_transfer
  - ClassicalFPP.SectionThree.terminal_typeB_parabolic_good_range
  - ClassicalFPP.SectionThree.terminal_typeD_parabolic_good_range
  - ClassicalFPP.SectionThree.terminal_typeB_realization_of_theorem23
  - ClassicalFPP.SectionThree.terminal_typeD_realization_of_theorem23
  - ClassicalFPP.ABPTV.ClassicalSelection.lemma35_B
  - ClassicalFPP.ABPTV.ClassicalSelection.lemma35_D
---

# 3.5 — The terminal inequalities in types B and D

**Statement.** Suppose all blocks are unitary of positive content, $`a_n>0`$, and the changes in [Theorem 3.1](../../../paper/03.md#L10)(1) transfer on each chain. Under Hypothesis 2.2, either $`2a_n>1`$ in type B or $`a_{n-1}+a_n>1`$ in type D gives good-range induction from the full unitary Levi.

**Proof.** The single-chain witness test excludes a gap greater than one within a chain. The positive block means determine the sign of the separated coordinates. The terminal test on p. 15 gives strict positivity of the short-root and sum-root pairings in type B and of the sum-root pairings in type D. These are precisely the remaining nilradical roots. $`\square`$

## Lean verification

The transfer hypotheses and terminal inequalities give positivity on every nilradical root. Good-range irreducibility identifies the selected simple subquotient with the full induced module.

**Assumptions.** [2](../../../paper/admissions.md#2-the-good-range)

**Lean.** [`lemma35_B_of_transfer`](../../../../../lean/AlgebraicFPP/LeftTerminalChains.lean#L45) · [`lemma35_D_of_transfer`](../../../../../lean/AlgebraicFPP/LeftTerminalChains.lean#L93) · [`terminal_typeB_positive_of_bottom_layer_transfer`](../../../../../lean/ClassicalFPP/SectionThreeTerminalTransfer.lean#L44) · [`terminal_typeD_positive_of_bottom_layer_transfer`](../../../../../lean/ClassicalFPP/SectionThreeTerminalTransfer.lean#L77) · [`terminal_typeB_parabolic_good_range`](../../../../../lean/ClassicalFPP/SectionThreeTerminalRange.lean#L20) · [`terminal_typeD_parabolic_good_range`](../../../../../lean/ClassicalFPP/SectionThreeTerminalRange.lean#L47) · [`terminal_typeB_realization_of_theorem23`](../../../../../lean/ClassicalFPP/SectionThreeSelectedRealization.lean#L61) · [`terminal_typeD_realization_of_theorem23`](../../../../../lean/ClassicalFPP/SectionThreeSelectedRealization.lean#L83) · [`lemma35_B`](../../../../../lean/AlgebraicFPP/Lemma35.lean#L43) · [`lemma35_D`](../../../../../lean/AlgebraicFPP/Lemma35.lean#L67)
