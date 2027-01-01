---
id: classical_fpp.result_4_10
title: Proposition 4.10 — Moving trivial characters (application to Theorem 1.1)
kind: proposition
status: proved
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
  - AlgebraicFPP.SplitSymplecticTheorem
  declarations:
  - ClassicalFPP.SectionFour.original_proposition410
  - ClassicalFPP.SectionFour.exists_proposition410_on_lowest
  - ClassicalFPP.SectionFour.proposition410_trivialLine_first_level
  - ClassicalFPP.SectionFour.proposition410_prescribed_family
  - ClassicalFPP.SectionFour.theorem11_split
---

# 4.10 — Moving trivial characters

**Statement in the manuscript.** Under the hypotheses of [Lemma 4.6](../../../paper/04.md#L72) some $`\tau\in T^+`$ satisfies (D1)–(D5) and (4) of [Theorem 3.12](../../../paper/03.md#L142).

**Proof.** The projection of the moving diagonal in (8) supplies a nonzero component. The local degrees are those of [Lemma 4.7](../../../paper/04.md#L82). For a moving exponent $`x_\iota`$, fixed plane parameter $`t_i`$ and fixed line exponent $`y`$, (11) gives $`x_\iota>A`$, $`x_\iota\pm t_i>(k_i+1)/2`$ and $`x_\iota\pm y>1`$. Thus [Remark 3.8](../../../paper/03.md#L100), [Lemma 4.8](../../../paper/04.md#L101) and [Lemma 4.9](../../../paper/04.md#L111) exclude zeros of the moving factors. The dominance and occurrence checks are on pp. 30–31. $`\square`$

## Application in Lean

The prescribed-quotient theorem starts with a quotient map. Its existence version constructs such a quotient from the lowest occurrence in the enlarged standard module. The resulting sign is then transferred to the first level.

**Assumptions.** [8(a)](../../../paper/admissions.md#8-normalized-standard-intertwining-operators) · [9](../../../paper/admissions.md#9-relative-lowest-degrees) · [10](../../../paper/admissions.md#10-the-positive-standard-image)

**Lean.** [`original_proposition410`](../../../../../lean/ClassicalFPP/SectionFourProposition410Proof.lean#L138) · [`exists_proposition410_on_lowest`](../../../../../lean/ClassicalFPP/SectionFourProposition410Proof.lean#L156) · [`proposition410_trivialLine_first_level`](../../../../../lean/ClassicalFPP/SectionFourTrivialFirstLevel.lean#L74) · [`proposition410_prescribed_family`](../../../../../lean/ClassicalFPP/SectionFourProposition410Proof.lean#L87) · [`theorem11_split`](../../../../../lean/AlgebraicFPP/SplitSymplecticTheorem.lean#L31)
