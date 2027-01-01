---
id: classical_fpp.result_8_case
title: The case of quaternionic orthogonal groups
kind: theorem
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_3
- classical_fpp.result_3_2
- classical_fpp.result_3_3
- classical_fpp.result_3_4
- classical_fpp.result_3_5
- classical_fpp.result_8_1
source:
  spans:
  - artifact: classical-fpp-70
    locator: pp. 61–62, proof of Theorem 1.1 in §8
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.StarLemma81Matrix
  - AlgebraicFPP.StarOriginalTheorem
  declarations:
  - ClassicalFPP.ABPTV.lemma81_matrix
  - ClassicalFPP.ABPTV.InvariantDifferentials.theorem11_star
---

# The quaternionic orthogonal case of [Theorem 1.1](../../../paper/01.md#L12)

Transfer on the positive blocks uses (18) and the exterior-square tensor rule. Apply [Lemma 8.1](../../../paper/08.md#L11) to the retained determinant character in a direction compatible with the ambient boundary. The last type D inequality and the residual ranks zero and one are treated on pp. 61–62.

## Lean verification

The determinant exponent determines the permitted direction. In the trivial case both signs are available, so one can choose the change compatible with the ambient boundary.

**Lean.** [`lemma81_matrix`](../../../../../lean/AlgebraicFPP/StarLemma81Matrix.lean#L35) · [`theorem11_star`](../../../../../lean/AlgebraicFPP/StarOriginalTheorem.lean#L38) · [Proof by cases](../../../../../lean/AlgebraicFPP/Paper.lean#L49) · [Assumptions](../../../paper/dependence.md)
