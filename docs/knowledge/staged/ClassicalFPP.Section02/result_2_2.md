---
id: classical_fpp.result_2_2
title: Lemma 2.2 — The differentiated compact-picture action
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section02
topics:
- ClassicalFPP.Section02
uses:
- classical_fpp.pair
- classical_fpp.compact
- classical_fpp.standard
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 4, Lemma 2.2
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The algebraic induction construction must supply this evaluation identity with the stated signs of $W_Y$
    and $\rho_P$. With repeated occurrences of $\tau$ the claim gives nonvanishing, not injectivity.
---

# The differentiated compact-picture action

**Statement.** Let $\phi:U\to\sigma$ be an $(M\cap K)$-intertwiner for normalized induction from $P=MAN$. For $Y\in\mathfrak p_0$ write $Y=Y_m+Y_a+Z-\theta Z$ and $W_Y=Z+\theta Z$. On the section associated with $u\in U$ the action is determined by the evaluation map $\Psi_\nu(Y\otimes u)=-\phi(W_Yu)+d\sigma(Y_m)\phi(u)+(\nu+\rho_P)(Y_a)\phi(u)$. Its projection onto a compact type $\tau$ is nonzero precisely when $\Psi_\nu$ is nonzero on $(\mathfrak p\otimes U)[\tau]$.

**Proof plan.**

1. At the identity decompose the infinitesimal generator into its compact, Levi, split and nilpotent components. Differentiate the defining equivariance relation, or prove the corresponding infinitesimal induction identity.
2. For the induced $K$-map $T_\Psi$ apply $P_\tau T_\Psi=T_\Psi P_\tau$ and evaluate the section at the identity. Conversely the vanishing of $\Psi$ on the full $\tau$-isotypic subspace implies vanishing at every translate.

**Verification required.** The algebraic induction construction must supply this evaluation identity with the stated signs of $W_Y$ and $\rho_P$. With repeated occurrences of $\tau$ the claim gives nonvanishing, not injectivity.

**Direct dependencies.** [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]], [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.standard|Normalized induced modules in the compact picture]].

Proposed declaration · `ClassicalFPP.compact_induction_transition_evaluation`. The Lean proof is outstanding.

Manuscript pp. 4. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/02.md#result-2-2).
