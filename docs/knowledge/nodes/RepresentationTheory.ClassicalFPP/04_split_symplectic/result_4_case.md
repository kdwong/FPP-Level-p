---
id: classical_fpp.result_4_case
title: The case of the split symplectic group
kind: theorem
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_4_3
- classical_fpp.result_4_5
- classical_fpp.result_4_10
source:
  spans:
  - artifact: classical-fpp-70
    locator: pp. 31–31, proof of Theorem 1.1 in §4
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.SplitSymplecticTheorem
  declarations:
  - ClassicalFPP.SectionFour.theorem11_split
---

# The split symplectic case of [Theorem 1.1](../../../paper/01.md#L12)

By [Proposition 4.3](../../../paper/04.md#L32) there is a moving line. If any such line has sign character, use [Proposition 4.5](../../../paper/04.md#L58). Otherwise use [Proposition 4.10](../../../paper/04.md#L121). Both contradict Hypothesis 2.2 by [Theorem 3.12](../../../paper/03.md#L142). See p. 31.

## Lean verification

The two cases are distinguished by the occurrence of an odd character among the moving lines. In each case the sign change on the selected quotient contradicts positivity on the first level.

**Lean.** [`theorem11_split`](../../../../../lean/AlgebraicFPP/SplitSymplecticTheorem.lean#L31) · [Proof by cases](../../../../../lean/AlgebraicFPP/Paper.lean#L49) · [Assumptions](../../../paper/dependence.md)
