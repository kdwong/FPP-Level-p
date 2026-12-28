---
id: classical_fpp.result_8_1
title: Lemma 8.1 — The residual determinant character
kind: lemma
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_4
- classical_fpp.result_3_6
- classical_fpp.result_3_7
- classical_fpp.result_3_12
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 58, Lemma 8.1
---

# 8.1 — The residual determinant character

**Statement.** Let $d=2r+\delta$, $r\geq1$, $\delta\in\{0,1\}$. On $\mathrm{SO}^*(2d)$ or its spin cover put $U_t=\det^t$ with $t=0$, allowing $t=\pm1/2$ on the cover. Let $J_t(x)$ be the constituent containing $U_t$ in minimal induction with compact character $U_t|_{K\cap M}$ and reduced-norm exponents $x_1\geq\cdots\geq x_r\geq0$. If its infinitesimal character is outside $\mathrm{FPP}$, then for every $\epsilon=\pm1$ with $\epsilon t\leq0$, the space $J_t(x)[U_t\otimes\mathfrak p^\epsilon]$ contains a negative vector for the form positive on $U_t$.

**Proof.** Decompose the defining space into two-planes and the possible last line. In the compact picture the plane area forms give the multiplicity space. The calculation on pp. 58–61 gives the exchange and end factors in the two directions. Move the pairs above an ordinary gap or all pairs for the terminal inequality. Injectivity is needed for the complementary factors on the specified sign. The internal factor may have a kernel throughout the deformation. The constant-rank argument of [Theorem 3.12](../../../paper/03.md#L142) therefore applies without inverting it. $\square$

## Lean verification

The assertion includes every allowed sign. In particular both noncompact directions must be treated for the trivial character.
