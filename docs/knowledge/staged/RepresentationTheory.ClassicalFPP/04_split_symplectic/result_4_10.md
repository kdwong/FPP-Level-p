---
id: classical_fpp.result_4_10
title: Proposition 4.10 — Moving trivial characters
kind: proposition
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_3_8
- classical_fpp.result_3_10
- classical_fpp.result_3_12
- classical_fpp.result_4_3
- classical_fpp.result_4_6
- classical_fpp.result_4_7
- classical_fpp.result_4_8
- classical_fpp.result_4_9
- classical_fpp.section_four_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 30, Proposition 4.10
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourProposition410Proof
  - ClassicalFPP.SectionFourTrivialFirstLevel
  declarations:
  - ClassicalFPP.SectionFour.original_proposition410
  - ClassicalFPP.SectionFour.proposition410_prescribed_family
  - ClassicalFPP.SectionFour.exists_proposition410_on_lowest
  - ClassicalFPP.SectionFour.proposition410_trivialLine_first_level
---

# 4.10 — Moving trivial characters

**Statement.** Under the hypotheses of [Lemma 4.6](../../../paper/04.md#L72) some $\tau\in T^+$ satisfies (D1)–(D5) and (4) of [Theorem 3.12](../../../paper/03.md#L142).

**Proof.** The projection of the moving diagonal in (8) supplies a nonzero component. The local degrees are those of [Lemma 4.7](../../../paper/04.md#L82). For a moving exponent $x_\iota$, fixed plane parameter $t_i$ and fixed line exponent $y$, (11) gives $x_\iota>A$, $x_\iota\pm t_i>(k_i+1)/2$ and $x_\iota\pm y>1$. Thus [Remark 3.8](../../../paper/03.md#L100), [Lemma 4.8](../../../paper/04.md#L101) and [Lemma 4.9](../../../paper/04.md#L111) exclude zeros of the moving factors. The dominance and occurrence checks are on pp. 30–31. $\square$

## Lean verification

The proof uses the indicated compact restriction, relative normalization, standard integral and image assumptions. These concern the actual induced family.

[`original_proposition410`](../../../../../lean/ClassicalFPP/SectionFourProposition410Proof.lean#L131) · [`proposition410_prescribed_family`](../../../../../lean/ClassicalFPP/SectionFourProposition410Proof.lean#L85) · [`exists_proposition410_on_lowest`](../../../../../lean/ClassicalFPP/SectionFourProposition410Proof.lean#L145) · [`proposition410_trivialLine_first_level`](../../../../../lean/ClassicalFPP/SectionFourTrivialFirstLevel.lean#L68)
