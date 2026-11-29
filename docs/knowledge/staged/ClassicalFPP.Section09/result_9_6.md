---
id: classical_fpp.result_9_6
title: Remark 9.6 — Spin splitting and naturality on orientation summands
kind: concept
status: staged
primary_topic: ClassicalFPP.Section09
topics:
- ClassicalFPP.Section09
uses:
- classical_fpp.result_9_4
- classical_fpp.result_9_5
- classical_fpp.spin
- classical_fpp.covering
- classical_fpp.standard
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 33, Remark 9.6
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Identify the lift on all connected factors and its compatibility with component actions and with simultaneous
    equal positive exponents.
---

# Spin splitting and naturality on orientation summands

**Statement.** In the spin Levi embedding, the double cover splits over the positive-determinant general linear subgroup. The orientation summands of 9.5 may accordingly be tensored with the residual genuine spin. Normalized sorting operators at equality respect the selected summands and are regular on the specified lowest local types, as are their inverses.

**Proof plan.**

1. On each compact rotation the lifted endpoints in the two orthogonal factors are $(-1,-1)$, trivial in their diagonal quotient. Deduce the splitting on the connected positive-determinant subgroup, including the fundamental-circle case.
2. Use functoriality and the normalized tempered operator at equality. Preserve the parity labeling under block permutations, and impose regularity on the actual compact restrictions used in 9.7.

**Verification required.** Identify the lift on all connected factors and its compatibility with component actions and with simultaneous equal positive exponents.

**Direct dependencies.** [[node:classical_fpp.result_9_4|Lemma 9.4]], [[node:classical_fpp.result_9_5|Lemma 9.5]], [[node:classical_fpp.spin|Compact spinors and Clifford multiplication]], [[node:classical_fpp.covering|Descent of modules under a finite central covering]], [[node:classical_fpp.standard|Normalized induced modules in the compact picture]].

Proposed intermediate identity · `ClassicalFPP.spinPositiveDeterminantLeviSplitting`. The Lean proof is outstanding.

Manuscript pp. 33. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/09.md#result-9-6).
