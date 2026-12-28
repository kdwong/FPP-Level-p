---
id: classical_fpp.result_6_4
title: Proposition 6.4 — Moving real lines in the orthogonal residual factor
kind: proposition
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_4
- classical_fpp.result_3_8
- classical_fpp.result_3_12
- classical_fpp.result_4_9
- classical_fpp.result_6_3
- classical_fpp.section_six_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 42, Proposition 6.4
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionSixProposition64
  declarations:
  - ClassicalFPP.SectionSix.proposition64
---

# 6.4 — Moving real lines in the orthogonal residual factor

**Statement.** Suppose the exponents of [Lemma 6.3](../../../paper/06.md#L31) are nonnegative and the selected quotient is Hermitian. Take a nonempty set $I$ of real lines. If $d=0$ and $c$ is odd, keep a zero exponent outside $I$. For $i\in I$ require
$$
x_i>d/2\ (d>0),\quad x_i+x_{i'}>1\ (i'\in I\setminus\{i\}),\quad
x_i-z>1,\qquad x_i-y_a>(l_a+1)/2
$$
for every fixed line exponent $z$ and every plane $a$. Increasing the $x_i$ on $I$ by the same $t\geq0$ satisfies [Theorem 3.12](../../../paper/03.md#L142) for a type in the ambient bottom layer.

**Proof.** Contract the first column against an odd moving axis when one exists, and otherwise take exterior multiplication by a moving axis. The orthogonal tensor and projection calculations on p. 43 give (4) and (D4). The local degrees on pp. 44–45 and the inequalities above give (D5). The zero line in odd split rank permits the required orientation. $\square$

## Lean verification

The column construction and local inequalities do not by themselves establish the identity of the selected quotient along the full ray.

[`proposition64`](../../../../../lean/ClassicalFPP/SectionSixProposition64.lean#L88)
