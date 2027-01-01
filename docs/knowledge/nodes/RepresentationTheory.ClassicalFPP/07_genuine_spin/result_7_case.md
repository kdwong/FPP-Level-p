---
id: classical_fpp.result_7_case
title: The case of genuine spin representations
kind: theorem
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_4
- classical_fpp.result_3_10
- classical_fpp.result_3_11
- classical_fpp.result_3_12
- classical_fpp.result_7_2
- classical_fpp.result_7_3
- classical_fpp.result_7_4
- classical_fpp.result_7_5
source:
  spans:
  - artifact: classical-fpp-70
    locator: pp. 55–57, proof of Theorem 1.1 in §7
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.PrincipalGenuineLines
  - AlgebraicFPP.PlaneSignatureFromProjection
  - AlgebraicFPP.ClassicalSignatureTransfer
  - AlgebraicFPP.OrthogonalDescent
  declarations:
  - ClassicalFPP.SectionSix.principal_genuine_lines
  - ClassicalFPP.SectionSeven.signature_from_projection
  - ClassicalFPP.ABPTV.descent_of_genuine_data
  - ClassicalFPP.SectionSix.theorem11_signature_by_descent
---

# The genuine spin case of [Theorem 1.1](../../../paper/01.md#L12)

In the remaining case move the planes of [Lemma 7.3](../../../paper/07.md#L35). The constants of [Lemma 7.4](../../../paper/07.md#L50) control the complementary factors. By [Lemma 7.5](../../../paper/07.md#L64) one can compare the same tempered summands at equal exponents. Apply [Lemma 3.11](../../../paper/03.md#L132) and [Theorem 3.12](../../../paper/03.md#L142) as on pp. 55–57.

## Lean verification

The split correspondence and the normalized operators on fine lines supply the genuine line images. The plane induction hypothesis supplies the mixed-signature series. Together with the integral result they give the full orthogonal deduction.

**Lean.** [`principal_genuine_lines`](../../../../../lean/AlgebraicFPP/PrincipalGenuineLines.lean#L51) · [`signature_from_projection`](../../../../../lean/AlgebraicFPP/PlaneSignatureFromProjection.lean#L76) · [`descent_of_genuine_data`](../../../../../lean/AlgebraicFPP/ClassicalSignatureTransfer.lean#L32) · [`theorem11_signature_by_descent`](../../../../../lean/AlgebraicFPP/OrthogonalDescent.lean#L131) · [Proof by cases](../../../../../lean/AlgebraicFPP/Paper.lean#L49) · [Assumptions](../../../paper/dependence.md)
