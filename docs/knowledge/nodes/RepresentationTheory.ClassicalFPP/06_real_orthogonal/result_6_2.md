---
id: classical_fpp.result_6_2
title: Proposition 6.2 — Transfer in integral rows (application to Theorem 1.1)
kind: proposition
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_3
- classical_fpp.result_3_2
- classical_fpp.result_6_1
- classical_fpp.section_six_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 39, Proposition 6.2
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionSixPermittedDirections
  - AlgebraicFPP.IntegralCoveredTransfer
  - ClassicalFPP.SectionSixProposition62
  - ClassicalFPP.SectionSixChainSeparation
  declarations:
  - ClassicalFPP.SectionSix.LowerBoundary.interior
  - ClassicalFPP.SectionSix.LowerBoundary.lower
  - ClassicalFPP.SectionSix.proposition62_on_cover
  - ClassicalFPP.SectionSix.proposition62
  - ClassicalFPP.SectionSix.LowerBoundary.no_crossing
---

# 6.2 — Transfer in integral rows

**Statement in the manuscript.** For integral rows the witnesses of [Theorem 3.2](../../../paper/03.md#L26) on positive blocks can be chosen to transfer to $`G`$. A terminal zero of an odd-dimensional row of positive content is increased whenever it must change.

**Proof.** Use the strict boundaries of [Lemma 6.1](../../../paper/06.md#L7). At the odd endpoint use the inward change or prescribe the even decrease as on pp. 39–40. The orthogonal vector tensor rule permits both allowed signs in a terminal even coordinate. Apply (1). $`\square`$

## Application in Lean

The interior and lower-boundary lemmas choose the direction. The vector tensor rule and the bottom-layer comparison then transfer the signs to the ambient first level.

**Lean.** [`interior`](../../../../../lean/ClassicalFPP/SectionSixPermittedDirections.lean#L74) · [`lower`](../../../../../lean/ClassicalFPP/SectionSixPermittedDirections.lean#L84) · [`proposition62_on_cover`](../../../../../lean/AlgebraicFPP/IntegralCoveredTransfer.lean#L51) · [`proposition62`](../../../../../lean/ClassicalFPP/SectionSixProposition62.lean#L54) · [`no_crossing`](../../../../../lean/ClassicalFPP/SectionSixChainSeparation.lean#L64)
