---
id: classical_fpp.result_9_3
title: Lemma 9.3 — Exceptional mixed residual factor and detecting weight
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section09
topics:
- ClassicalFPP.Section09
uses:
- classical_fpp.result_9_2
- classical_fpp.result_3_2
- classical_fpp.result_3_3
- classical_fpp.bottom
- classical_fpp.branching
- classical_fpp.spin
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 30–31, Lemma 9.3
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Verify the contragredient chain's direction and both outer boundaries, including the top rectangle of content
    $1/2$ and the even-circle case.
---

# Exceptional mixed residual factor and detecting weight

**Statement.** In the exceptional case of 9.2 choose a lowest type with terminal odd string $(1/2)^s$. Retain its sites $Y_t=2t-1/2$ and the even sites $X_1<\cdots<X_r\le 2s+1/2$. With $m=s-r$ the factor is $\operatorname{Spin}_0(2r,2s+1)$ with lowest type $V_\lambda\boxtimes S$, where $S$ is the odd spin, $\lambda_i=l_i-1/2$ and $2m+3\ge l_1\ge\cdots\ge l_r\ge2$. Its data are $D_{l_i}|\det|^{x_i}$, $x_i\ge0$, and the spin of $\operatorname{Spin}(2m+1)$. Under first-level positivity, $I=\{i:x_i\ge(l_i-1)/2+h\}$ is nonempty. If $k_0=\min_{i\in I} l_i$ and $j$ is its first occurrence in the whole list, $V_{\lambda+e_j}\boxtimes S$ is ambient bottom layer.

**Proof plan.**

1. Match $X_i=Y_{t_i}+\epsilon_i$ with $\epsilon_i\in\{0,1\}$. Read off $l_{r+1-i}=2(t_i-i)+2+\epsilon_i$ and the unmatched contents $1,\ldots,m$. Check completeness at the first exterior site.
2. A retained rectangle of content $1/2$ forces a negative lower endpoint. Otherwise reflect a chain with an exterior negative endpoint by contragredience and use 3.3 to contradict positivity unless some retained endpoint is negative.
3. If increasing the first entry of degree $k_0$ violates the exterior inequality, the top retained block is rectangular of content $m+1/2$ or balanced of content $m+1$. Use respectively the directional rectangular witness or the inward parallelogram witness. Check the exterior inequalities, then tensor occurrence by the even defining tensor rule and odd Clifford multiplication.

**Verification required.** Verify the contragredient chain's direction and both outer boundaries, including the top rectangle of content $1/2$ and the even-circle case.

**Direct dependencies.** [[node:classical_fpp.result_9_2|Proposition 9.2]], [[node:classical_fpp.result_3_2|Lemma 3.2]], [[node:classical_fpp.result_3_3|Proposition 3.3]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]], [[node:classical_fpp.spin|Compact spinors and Clifford multiplication]].

Proposed declaration · `ClassicalFPP.spinMixedExceptionalResidual`. The Lean proof is outstanding.

Manuscript pp. 30–31. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/09.md#result-9-3).
