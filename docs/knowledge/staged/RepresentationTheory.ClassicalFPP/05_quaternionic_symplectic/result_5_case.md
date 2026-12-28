---
id: classical_fpp.result_5_case
title: The case of the quaternionic symplectic group
kind: theorem
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_3
- classical_fpp.result_3_1
- classical_fpp.result_3_2
- classical_fpp.result_3_3
- classical_fpp.result_3_4
- classical_fpp.result_5_1
- classical_fpp.result_5_2
- classical_fpp.result_5_3
source:
  spans:
  - artifact: classical-fpp-70
    locator: pp. 37–38, proof of Theorem 1.1 in §5
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFiveOriginalConclusion
  declarations:
  - ClassicalFPP.SectionFive.original_sectionFiveConclusion
---

# The quaternionic symplectic case of [Theorem 1.1](../../../paper/01.md#L12)

Separation and [Lemma 5.1](../../../paper/05.md#L7) reduce the gap to the residual factor. The bounds for the two possible moving degrees on pp. 37–38 give the hypotheses of [Proposition 5.3](../../../paper/05.md#L41). Apply [Theorem 3.12](../../../paper/03.md#L142).

**Scope.** This is the unnumbered application of the preceding results. The complete group case requires all the stated identifications.

[`original_sectionFiveConclusion`](../../../../../lean/ClassicalFPP/SectionFiveOriginalConclusion.lean#L51)
