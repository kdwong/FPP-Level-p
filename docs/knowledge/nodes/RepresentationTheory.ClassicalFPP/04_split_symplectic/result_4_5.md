---
id: classical_fpp.result_4_5
title: Proposition 4.5 — A moving sign character (application to Theorem 1.1)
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
- classical_fpp.result_4_4
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 24, Proposition 4.5
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourProposition45Proof
  declarations:
  - ClassicalFPP.SectionFour.original_proposition45
---

# 4.5 — A moving sign character

**Statement in the manuscript.** Let $`E`$ be the set of moving real lines of §4.3, whose nonnegative exponents are at least $`h`$. If $`E`$ contains a sign line, then
```math
\tau_-=(1^{s+j-1},0^b,(-1)^{s+1})
```
satisfies (D1)–(D5) and (4) of [Theorem 3.12](../../../paper/03.md#L142).

**Proof.** Increase the exponents on $`E`$ together. The internal twist is central. In the transpose of (8) the sign lines give linearly independent exterior products and hence a nonzero projection. Equal-parity line exchanges have degrees zero and two, and opposite parities require only degree one. The plane exchange uses its lowest degree. The end and line parameters avoid the zeros listed on p. 25. The outer inequalities of [Lemma 4.4](../../../paper/04.md#L42) give the required dominant change in the dual symmetric square. $`\square`$

## Application in Lean

The two conclusions concern the sign character before and after a proper central cut. The standard image and normalized operators are applied to the selected summand.

**Assumptions.** [6(a)](../../../paper/admissions.md#6-fine-types-and-ordinary-induction) · [8(a)](../../../paper/admissions.md#8-normalized-standard-intertwining-operators) · [10](../../../paper/admissions.md#10-the-positive-standard-image)

**Lean.** [`original_proposition45`](../../../../../lean/ClassicalFPP/SectionFourProposition45Proof.lean#L531)
