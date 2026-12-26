---
id: classical_fpp.result_3_1
title: External theorem 3.1 — Directional unitary signatures
kind: theorem
status: proved
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_2_1
- classical_fpp.result_2_3
- classical_fpp.result_3_2
- classical_fpp.external_unitary_statements
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 4, External theorem 3.1
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The proof applies to every standard matrix realization under the external hypotheses of Theorem
    3.2, lowest-type selection, Wong's orientation criterion and contragredient duality on compact types.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThreeUnitary
  declarations:
  - ClassicalFPP.standardUnitaryTheorem31
verification:
  statement: accepted
  proof: accepted
  alignment: pending
---

# Directional unitary signatures

**Statement.** For a Hermitian fundamental $U(p,q)$ module with a signed spectral gap greater than one, every lowest type on which the form is positive has a directional neighbor with a negative vector. The local module of a rectangular block centered in the gap has witnesses in both directions. For a semi-spherical chain of contents at most $\ell$ whose terminal block crosses $(\ell,h)$ with $h-\ell>1$, a witness is the lowest weight plus $e_1-f_{s_1+\cdots+s_j}$ for some $j$ in the rows displayed in the manuscript, or its row interchange. A parallelogram may be reversed in the same module precisely when all paired real exponents are nonzero.

**Proof.**

1. Apply the common local sign calculation of Theorem 3.2 in both directions for an isolated rectangle. For a constant row, prescribe the opposite row at the smallest content. Strictness forces the raised coordinate to be the first and the lowered coordinate to end a constant segment.
2. Successive contents differ by at most one. If no center is inside the gap, all centers are on the same side. Apply the interior or exterior assertion of Theorem 3.2, passing to the contragredient for a gap below the centers. Under duality negate both rows, reverse their order and interchange the two shifts.
3. By lowest-type selection and the $R$-group calculation of Wong, Example 4.9, reversal preserves the module exactly when each paired exponent is positive. These exponents are nonnegative, so positivity is equivalent to nonvanishing. $\square$

**Scope.** The proof applies to every standard matrix realization under the external hypotheses of Theorem 3.2, lowest-type selection, Wong's orientation criterion and contragredient duality on compact types.

**Existing declarations.** `ClassicalFPP.StandardUnitaryTheorem31Statement`, `ClassicalFPP.standardUnitaryTheorem31`.

**Direct dependencies.** [[node:classical_fpp.result_2_1|Definition 2.1]], [[node:classical_fpp.result_2_3|Theorem 2.3]], [[node:classical_fpp.result_3_2|External theorem 3.2]], [[node:classical_fpp.external_unitary_statements|The propositions for the external unitary signature theorems]].

[Paper, p. 4](../../../../paper/FPP_Classical_Revised.pdf#page=4) · [TeX source, line 208](../../../../paper/FPP_Classical_Revised.tex#L208).
