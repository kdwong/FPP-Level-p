---
id: classical_fpp.unitary
title: Directional signatures for unitary groups
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.level
- classical_fpp.bottom
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 6–10
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Outer boundary inequalities for transfer are the additional conclusion of Proposition 3.3.
---

# Directional signatures for unitary groups

**Statement.** Use the fundamental, rectangular and oriented semi-spherical assertions (U1)–(U3) under precisely the block, plateau and spectral-gap conditions stated in External [[node:classical_fpp.result_3_1|Theorem 3.1]].

**Proof plan.**

1. Match the two row labels, the chosen lowest type, determinant twist, normalization of the Hermitian form and the distinction between $\mathfrak p^+$ and $\mathfrak p^-$. Use Wong, Theorems 5.2 and 5.8 and formulas (5.3)–(5.4).

**Verification required.** Outer boundary inequalities for transfer are the additional conclusion of [[node:classical_fpp.result_3_3|Proposition 3.3]].

**Direct dependencies.** [[node:classical_fpp.level|All lowest types and their first noncompact level]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]].

Proposed declaration · `ClassicalFPP.wong_directionalSignatures`. The Lean proof is outstanding.
