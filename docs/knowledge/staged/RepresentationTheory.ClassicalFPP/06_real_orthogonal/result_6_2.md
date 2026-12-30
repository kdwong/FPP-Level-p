---
id: classical_fpp.result_6_2
title: Proposition 6.2 — Transfer in integral rows
kind: proposition
status: staged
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
  - ClassicalFPP.SectionSixProposition62
  declarations:
  - ClassicalFPP.SectionSix.proposition62
---

# 6.2 — Transfer in integral rows

**Statement.** For integral rows the witnesses of [Theorem 3.2](../../../paper/03.md#L26) on positive blocks can be chosen to transfer to $G$. A terminal zero of an odd-dimensional row of positive content is increased whenever it must change.

**Proof.** Use the strict boundaries of [Lemma 6.1](../../../paper/06.md#L7). At the odd endpoint use the inward change or prescribe the even decrease as on pp. 39–40. The orthogonal vector tensor rule permits both allowed signs in a terminal even coordinate. Apply (1). $\square$

## Lean verification

The choice of a permitted witness in every endpoint case is required in addition to the compact inequalities.

[`proposition62`](../../../../../lean/ClassicalFPP/SectionSixProposition62.lean#L54)
