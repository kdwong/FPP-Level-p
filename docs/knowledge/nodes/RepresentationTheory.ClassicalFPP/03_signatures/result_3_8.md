---
id: classical_fpp.result_3_8
title: Remark 3.8 — Circle degrees for two real lines
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 16, Remark 3.8
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeRankOneAction
  - ClassicalFPP.SectionThreeSl2Factorization
  - ClassicalFPP.SectionThreeCircle
  declarations:
  - ClassicalFPP.SectionThree.normalized_principal_series_raising_vector
  - ClassicalFPP.SectionThree.sl2_upperTriangular_rotation_factorization
  - ClassicalFPP.SectionThree.real_line_pair_degrees
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# 3.8 — Circle degrees for two real lines

For $\mathrm{SL}(2,\mathbb R)$ the raising operator has $R_uv_j=(u+j+1)v_{j+2}/2$. Intertwining with the opposite parameter gives
```math
\frac{a_{j+2}(u)}{a_j(u)}=\frac{j+1-u}{j+1+u}.
```
The comparisons $0\to2$ and $-1\to1$ give constants $1$ and $0$ respectively.

## Lean verification

The raising-vector calculation and the ratio of consecutive coefficients are established in the rank-one model.

[`normalized_principal_series_raising_vector`](../../../../../lean/ClassicalFPP/SectionThreeRankOneAction.lean#L247) · [`sl2_upperTriangular_rotation_factorization`](../../../../../lean/ClassicalFPP/SectionThreeSl2Factorization.lean#L24) · [`real_line_pair_degrees`](../../../../../lean/ClassicalFPP/SectionThreeCircle.lean#L54)
