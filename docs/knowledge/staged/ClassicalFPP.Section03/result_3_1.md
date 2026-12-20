---
id: classical_fpp.result_3_1
title: External theorem 3.1 — Directional unitary signatures
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_2_1
- classical_fpp.external_unitary_statements
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 4, External theorem 3.1
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Section 3 of the manuscript proves the prescribed-lowest-type and directional forms, refining Wong's
    Theorems 5.2 and 5.8. The Lean declaration states the proposition over the standard matrix data.
---

# Directional unitary signatures

**Statement.** For a Hermitian fundamental $U(p,q)$ module with a signed spectral gap greater than one, every lowest type on which the form is positive has a directional neighbor with a negative vector. The local module of a rectangular block centered in the gap has witnesses in both directions. For a semi-spherical chain of contents at most $\ell$ whose terminal block crosses $(\ell,h)$ with $h-\ell>1$, a witness is the lowest weight plus $e_1-f_{s_1+\cdots+s_j}$ for some $j$ in the rows displayed in the manuscript, or its row interchange. A parallelogram may be reversed in the same module precisely when all paired real exponents are nonzero.

**Proof plan.**

1. Use the local rank-one factors on the rectangle and semi-spherical types specified in the manuscript. The interior and exterior boundary arguments give witnesses from the prescribed lowest type, with contragredient duality for a gap below every center.
2. For reversal, both determinant types survive when all exponents are positive. At a zero exponent a normalized sign change in the tempered induction separates the two determinant types.

**Verification required.** Section 3 of the manuscript proves the prescribed-lowest-type and directional forms, refining Wong's Theorems 5.2 and 5.8. The Lean declaration states the proposition over the standard matrix data.

**Existing declarations.** `ClassicalFPP.StandardUnitaryTheorem31Statement`.

**Direct dependencies.** [[node:classical_fpp.result_2_1|Definition 2.1]], [[node:classical_fpp.external_unitary_statements|The propositions for the external unitary signature theorems]].

[Paper, p. 4](../../../../paper/FPP_Classical_Revised.pdf#page=4) · [TeX source, line 208](../../../../paper/FPP_Classical_Revised.tex#L208).
