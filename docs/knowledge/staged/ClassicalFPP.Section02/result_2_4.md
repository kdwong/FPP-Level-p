---
id: classical_fpp.result_2_4
title: Remark 2.4 — Circle transitions and parity
kind: concept
status: staged
primary_topic: ClassicalFPP.Section02
topics:
- ClassicalFPP.Section02
uses:
- classical_fpp.result_2_2
- classical_fpp.rankone
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 4, Remark 2.4
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Keep the signed circle weight, the nonnegative angular degree, and the normalization of the split parameter
    distinct.
---

# Circle transitions and parity

**Statement.** For the principal series of $SL(2,\mathbb R)$ with split parameter $u$, the coefficient of the raising map from circle weight $j$ to $j+2$ is $(u+j+1)/2$. At an exchange of real characters with exponents $x,y$ take $u=x-y$. Among angular degrees at most two the equal-parity fibers have degrees $0,2$ and threshold $1$, and the opposite-parity fibers have degree $1$. The transition between weights $-1$ and $1$ has threshold zero.

**Proof plan.**

1. Apply the compact-picture action to the weight vector $e^{ij\vartheta}$; the compact derivative, density factor and real parameter contribute $j$, $1$ and $u$.
2. Restrict the resulting circle characters to the inducing signs to list the degrees. Compare the appropriate two raising coefficients after $u$ is replaced by $-u$.

**Verification required.** Keep the signed circle weight, the nonnegative angular degree, and the normalization of the split parameter distinct.

**Direct dependencies.** [[node:classical_fpp.result_2_2|Lemma 2.2]], [[node:classical_fpp.rankone|Rank-one normalized transitions]].

Proposed intermediate identity · `ClassicalFPP.circle_weight_raising_coefficient`. The Lean proof is outstanding.

Manuscript pp. 4. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/02.md#result-2-4).
