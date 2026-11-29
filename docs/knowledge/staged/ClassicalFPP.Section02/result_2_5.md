---
id: classical_fpp.result_2_5
title: Lemma 2.5 — A compact Casimir difference
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section02
topics:
- ClassicalFPP.Section02
uses:
- classical_fpp.compact
- classical_fpp.rankone
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 4, Lemma 2.5
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: In an algebraic treatment prove the projected commutator identity in the enveloping algebra or supply it
    by a proved comparison. The Casimir eigenvalues alone do not show that $P_\tau M_f|_U$ is nonzero.
---

# A compact Casimir difference

**Statement.** Let $C$ be the positive compact Casimir on a homogeneous vector bundle and assume that it differs from the connection Laplacian by a scalar on the inducing fiber. Let $M_f$ be multiplication by a restricted linear coordinate. Suppose the differentiated action on the projected transition is $-b\nabla_{\operatorname{grad} f}+(u+\rho_0)M_f$ with $b\Delta f=2\rho_0 f$. Then $\kappa=\frac b2(c_\tau-c_U)$, where $c_\tau,c_U$ are the compact Casimir eigenvalues.

**Proof plan.**

1. Use the positive-Laplacian product rule $[C,M_f]=M_{\Delta f}-2\nabla_{\operatorname{grad} f}$. The differentiated action becomes $uM_f+\frac b2[C,M_f]$.
2. Compress to the map from $U$ to $\tau$ to obtain $(u+\frac b2(c_\tau-c_U))P_\tau M_f|_U$.

**Verification required.** In an algebraic treatment prove the projected commutator identity in the enveloping algebra or supply it by a proved comparison. The Casimir eigenvalues alone do not show that $P_\tau M_f|_U$ is nonzero.

**Direct dependencies.** [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.rankone|Rank-one normalized transitions]].

Proposed declaration · `ClassicalFPP.transition_constant_of_casimir_difference`. The Lean proof is outstanding.

Manuscript pp. 4. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/02.md#result-2-5).
