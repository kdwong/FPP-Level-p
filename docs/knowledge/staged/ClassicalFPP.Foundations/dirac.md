---
id: classical_fpp.dirac
title: Parthasarathy's Dirac square
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.spin
- classical_fpp.forms
- classical_fpp.character
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 39–40
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: This result is required only by the rank-one refinement.
---

# Parthasarathy's Dirac square

**Statement.** For the invariant form on $X$ tensored with the positive spinor form, use the algebraic Dirac operator on $X\otimes S$. On a specified compact spin type its square acts by the difference of the compact shifted squared norm and the squared norm of the infinitesimal character, in the manuscript's normalization.

**Proof plan.**

1. Relate the compact and full Casimir actions using Parthasarathy's formula and compute the grade-zero and first-level components in Theorem A.2.

**Verification required.** This result is required only by the rank-one refinement.

**Direct dependencies.** [[node:classical_fpp.spin|Compact spinors and Clifford multiplication]], [[node:classical_fpp.forms|Invariant Hermitian forms and their restrictions]], [[node:classical_fpp.character|Real infinitesimal character]].

Proposed declaration · `ClassicalFPP.diracSquare_onCompactType`. The Lean proof is outstanding.
