---
id: classical_fpp.result_3_8
title: Remark 3.8 — Circle degrees for real lines
kind: lemma
status: proved
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.section_three_proofs
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 10, Remark 3.8
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The raising equality is proved in the independently defined normalized induction. The parabolic-rotation
    factorization is proved for the actual SL(2,R). Each application must use the same infinitesimal-character
    and exponent convention as its rank-one exchange.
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

# Circle degrees for real lines

**Statement.** For $SL(2,\mathbb R)$, $R_uv_j=(u+j+1)v_{j+2}/2$. Two real lines of equal parity contribute degrees zero and two with threshold one; opposite parities give degree one. The end transition from degree $-1$ to degree one has threshold zero.

**Proof.**

1. Evaluate the raising operator on the circle weight vectors and compare the two adjacent weights in each allowed parity. $\square$

**Scope.** The raising equality is proved in the independently defined normalized induction. The parabolic-rotation factorization is proved for the actual SL(2,R). Each application must use the same infinitesimal-character and exponent convention as its rank-one exchange.

**Existing declarations.** `ClassicalFPP.SectionThree.normalized_principal_series_raising_vector`, `ClassicalFPP.SectionThree.sl2_upperTriangular_rotation_factorization`, `ClassicalFPP.SectionThree.real_line_pair_degrees`.

**Direct dependencies.** [[node:classical_fpp.section_three_proofs|General spectral, compact-action, and deformation results of Section 3]].

[Paper, p. 10](../../../../paper/FPP_Classical_Revised.pdf#page=10) · [TeX source, line 457](../../../../paper/FPP_Classical_Revised.tex#L457).
