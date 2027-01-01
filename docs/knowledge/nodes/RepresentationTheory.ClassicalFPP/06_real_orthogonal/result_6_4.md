---
id: classical_fpp.result_6_4
title: Proposition 6.4 — Moving real lines in the orthogonal residual factor (application to Theorem 1.1)
kind: proposition
status: proved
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
  - AlgebraicFPP.IntegralOrdinaryReferences
  - ClassicalFPP.SectionSixProposition64
  - AlgebraicFPP.OrthogonalDescent
  declarations:
  - ClassicalFPP.SectionSix.integral_projection
  - ClassicalFPP.SectionSix.proposition64
  - ClassicalFPP.SectionSix.firstLevel_by_descent
---

# 6.4 — Moving real lines in the orthogonal residual factor

**Statement in the manuscript.** Suppose the exponents of [Lemma 6.3](../../../paper/06.md#L31) are nonnegative and the selected quotient is Hermitian. Take a nonempty set $`I`$ of real lines. If $`d=0`$ and $`c`$ is odd, keep a zero exponent outside $`I`$. For $`i\in I`$ require
```math
x_i>d/2\ (d>0),\quad x_i+x_{i'}>1\ (i'\in I\setminus\{i\}),\quad
x_i-z>1,\qquad x_i-y_a>(l_a+1)/2
```
for every fixed line exponent $`z`$ and every plane $`a`$. Increasing the $`x_i`$ on $`I`$ by the same $`t\geq0`$ satisfies [Theorem 3.12](../../../paper/03.md#L142) for a type in the ambient bottom layer.

**Proof.** Contract the first column against an odd moving axis when one exists, and otherwise take exterior multiplication by a moving axis. The orthogonal tensor and projection calculations on p. 43 give (4) and (D4). The local degrees on pp. 44–45 and the inequalities above give (D5). The zero line in odd split rank permits the required orientation. $`\square`$

## Application in Lean

The common full rotation acts trivially on the integral quotient. The projection uses four external results. The first-level argument descends through the compact quotient before applying this projection.

**Assumptions.** [5](../../../paper/admissions.md#5-the-cartan-involution) · [7(a)](../../../paper/admissions.md#7-orthogonal-and-quaternionic-symplectic-groups) · [8(c)](../../../paper/admissions.md#8-normalized-standard-intertwining-operators) · [11](../../../paper/admissions.md#11-unitary-induction-on-a-face)

**Lean.** [`integral_projection`](../../../../../lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L40) · [`proposition64`](../../../../../lean/ClassicalFPP/SectionSixProposition64.lean#L94) · [`firstLevel_by_descent`](../../../../../lean/AlgebraicFPP/OrthogonalDescent.lean#L51)
