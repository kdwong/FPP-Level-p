---
id: classical_fpp.result_7_2
title: Proposition 7.2 — Reduction to mixed parity (application to Theorem 1.1)
kind: proposition
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_3_2
- classical_fpp.result_3_3
- classical_fpp.result_3_4
- classical_fpp.result_3_5
- classical_fpp.result_6_1
- classical_fpp.result_7_1
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 48, Proposition 7.2
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionSevenCases
  - ClassicalFPP.SectionSevenExposed
  declarations:
  - ClassicalFPP.SectionSeven.proposition72
  - ClassicalFPP.SectionSeven.proposition72_signature
---

# 7.2 — Reduction to mixed parity

**Statement in the manuscript.** Under the hypotheses of [Theorem 1.1](../../../paper/01.md#L12) and Hypothesis 2.2, if $`\Lambda\notin\mathrm{FPP}`$ the only remaining possibility, up to interchanging the rows, is
```math
(P,Q)=(2P',2Q'+1),\qquad c(B)>0\text{ for every compact site }B,\qquad
a_i-a_{i+1}\leq1\ (i<n),\qquad \tfrac12<h=a_n\leq1,
```
where $`a_1\geq\cdots\geq a_n`$ are the absolute spectral coordinates. The odd row of a permitted lowest type ends in $`1/2`$.

**Proof.** Apply the half-integral version of the content calculation of [Lemma 6.1](../../../paper/06.md#L7). Separate initial segments as in [Lemma 3.3](../../../paper/03.md#L43) and [Lemma 3.4](../../../paper/03.md#L53), and use [Lemma 7.1](../../../paper/07.md#L7) for the minimal residual cases. The last-coordinate and orientation checks on pp. 48–50 leave exactly the displayed mixed signature. $`\square`$

## Application in Lean

For the selected signed parameter the positive factors, the minimal series and the split zero condition exclude the other signatures when there is no separating cut.

[Hypotheses for the genuine series](../../../paper/dependence.md#the-three-hypotheses-of-section-7)

**Lean.** [`proposition72`](../../../../../lean/ClassicalFPP/SectionSevenCases.lean#L68) · [`proposition72_signature`](../../../../../lean/ClassicalFPP/SectionSevenExposed.lean#L50)
