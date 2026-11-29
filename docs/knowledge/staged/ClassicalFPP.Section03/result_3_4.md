---
id: classical_fpp.result_3_4
title: Remark 3.4 — The compact multiplicity is required only on the detecting type
kind: concept
status: staged
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_2_4
- classical_fpp.result_3_2
- classical_fpp.image
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 9, Remark 3.4
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: This illustration explains why the local proof restricts attention to the inward detecting type. It is
    not a counterexample to the first-level conclusion.
---

# The compact multiplicity is required only on the detecting type

**Statement.** A standard module need not agree with its irreducible quotient on all compact types at the first noncompact level. A reducible odd principal series of $U(1,1)$ already illustrates the failure. The type in [[node:classical_fpp.result_3_2|Lemma 3.2]] requires only its own multiplicity calculation.

**Proof plan.**

1. For an explicit illustration restrict to the derived $SL(2,\mathbb R)$ and take the odd integral-parity principal series at split parameter $u=2$. The finite-dimensional quotient is the two-dimensional irreducible representation with circle weights $\pm1$. Extend by a compatible central character of $U(1,1)$.
2. The standard module contains all odd circle weights. Weights $\pm3$ occur in the tensor of a lowest type with $\mathfrak p$ but disappear in the quotient, whereas $\pm1$ survive. Verify the orientation of the quotient with the normalized inducing convention.

**Verification required.** This illustration explains why the local proof restricts attention to the inward detecting type. It is not a counterexample to the first-level conclusion.

**Direct dependencies.** [[node:classical_fpp.result_2_4|Remark 2.4]], [[node:classical_fpp.result_3_2|Lemma 3.2]], [[node:classical_fpp.image|The image of the normalized long intertwiner]].

Proposed intermediate identity · `ClassicalFPP.odd_unitary_principal_series_first_level_loss`. The Lean proof is outstanding.

Manuscript pp. 9. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/03.md#result-3-4).
