---
id: classical_fpp.result_3_5
title: Lemma 3.5 — The terminal inequalities in types B and D
kind: lemma
status: staged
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
  - ClassicalFPP.SectionThreeTerminalTransfer
  - ClassicalFPP.SectionThreeTerminalRange
  - ClassicalFPP.SectionThreeSelectedRealization
  declarations:
  - ClassicalFPP.UnitaryMatrixCoordinates.terminal_typeB_positive_of_bottom_layer_transfer
  - ClassicalFPP.UnitaryMatrixCoordinates.terminal_typeD_positive_of_bottom_layer_transfer
  - ClassicalFPP.SectionThree.terminal_typeB_parabolic_good_range
  - ClassicalFPP.SectionThree.terminal_typeD_parabolic_good_range
  - ClassicalFPP.SectionThree.terminal_typeB_realization_of_theorem23
  - ClassicalFPP.SectionThree.terminal_typeD_realization_of_theorem23
---

# 3.5 — The terminal inequalities in types B and D

**Statement.** Suppose all blocks are unitary of positive content, $a_n>0$, and the changes in [Theorem 3.1](../../../paper/03.md#L10)(1) transfer on each chain. Under Hypothesis 2.2, either $2a_n>1$ in type B or $a_{n-1}+a_n>1$ in type D gives good-range induction from the full unitary Levi.

**Proof.** The single-chain witness test excludes a gap greater than one within a chain. The positive block means determine the sign of the separated coordinates. The terminal test on p. 15 gives strict positivity of the short-root and sum-root pairings in type B and of the sum-root pairings in type D. These are precisely the remaining nilradical roots. $\square$

## Lean verification

The proof isolates the numerical terminal tests and the transfer hypothesis. Passing from the comparison to a realization uses the indicated range theorem.

[`terminal_typeB_positive_of_bottom_layer_transfer`](../../../../../lean/ClassicalFPP/SectionThreeTerminalTransfer.lean#L44) · [`terminal_typeD_positive_of_bottom_layer_transfer`](../../../../../lean/ClassicalFPP/SectionThreeTerminalTransfer.lean#L77) · [`terminal_typeB_parabolic_good_range`](../../../../../lean/ClassicalFPP/SectionThreeTerminalRange.lean#L20) · [`terminal_typeD_parabolic_good_range`](../../../../../lean/ClassicalFPP/SectionThreeTerminalRange.lean#L47) · [`terminal_typeB_realization_of_theorem23`](../../../../../lean/ClassicalFPP/SectionThreeSelectedRealization.lean#L55) · [`terminal_typeD_realization_of_theorem23`](../../../../../lean/ClassicalFPP/SectionThreeSelectedRealization.lean#L76)
