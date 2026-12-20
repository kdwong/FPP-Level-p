---
id: classical_fpp.result_7_5
title: Lemma 7.5 — Orientation parity under tempered plane permutations
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section07
topics:
- ClassicalFPP.Section07
uses:
- classical_fpp.result_7_4
- classical_fpp.gltransfer
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 27, Lemma 7.5
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Verify the two inequivalent orientations and their preservation by the normalized plane interchange
    at equality.
---

# Orientation parity under tempered plane permutations

**Statement.** For $a\geq1$ and $l_i\geq2$, the tempered representation of $\mathrm{GL}(2a,\mathbb R)$ induced from $D_{l_1}\boxtimes\cdots\boxtimes D_{l_a}$ restricts to its positive-determinant subgroup as two inequivalent irreducible representations. They are indexed by the parity of the number of negatively oriented planes. Plane permutations preserve this parity. The assertion holds for products restricted to positive total determinant and for the corresponding spin Levi.

**Proof plan.**

1. Use irreducibility of the full tempered induction and restriction to the index-two subgroup. The two orientation classes are represented in the inducing fiber.
2. Show that each plane interchange has determinant one, that the cover splits on the positive general linear subgroup, and that the normalized interchange preserves the chosen summand at equal exponents.

**Verification required.** Verify the two inequivalent orientations and their preservation by the normalized plane interchange at equality.

**Direct dependencies.** [[node:classical_fpp.result_7_4|Lemma 7.4]], [[node:classical_fpp.gltransfer|General linear transfer and tempered irreducibility]].

[Paper, p. 27](../../../../paper/FPP_Classical_Revised.pdf#page=27) · [TeX source, line 1475](../../../../paper/FPP_Classical_Revised.tex#L1475).
