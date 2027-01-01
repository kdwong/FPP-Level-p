---
id: classical_fpp.result_6_case
title: The case of real orthogonal groups
kind: theorem
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_3_3
- classical_fpp.result_3_4
- classical_fpp.result_3_5
- classical_fpp.result_6_1
- classical_fpp.result_6_2
- classical_fpp.result_6_3
- classical_fpp.result_6_4
- classical_fpp.result_10_1
source:
  spans:
  - artifact: classical-fpp-70
    locator: pp. 45–46, proof of Theorem 1.1 in §6
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.IntegralOrdinaryReferences
  - AlgebraicFPP.OrthogonalDescent
  declarations:
  - ClassicalFPP.SectionSix.integral_projection
  - ClassicalFPP.SectionSix.firstLevel_by_descent
---

# The real orthogonal case of [Theorem 1.1](../../../paper/01.md#L12)

Use [Proposition 6.2](../../../paper/06.md#L21) for positive blocks. For an ordinary gap use [Proposition 6.4](../../../paper/06.md#L46) on the large real exponents. The terminal type D inequality requires the separate zero and nonzero last-coordinate cases on pp. 45–46. Nongenuine representations on the spin cover are handled by [Lemma 10.1](../../../paper/10.md#L7).

## Lean verification

For integral rows the common full rotation acts trivially after passage to the quotient. The projection uses entries 5, 6(c), 8(c) and 11. It is independent of the three hypotheses for genuine representations.

**Lean.** [`integral_projection`](../../../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L40) · [`firstLevel_by_descent`](../../../../../lean/AlgebraicFPP/OrthogonalDescent.lean#L51) · [Proof by cases](../../../../../lean/AlgebraicFPP/Paper.lean#L49) · [Assumptions](../../../paper/dependence.md)
