---
id: classical_fpp.result_9_2
title: Proposition 9.2 — Transfer to real and quaternionic general linear groups
kind: proposition
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_3
- classical_fpp.result_9_1
- classical_fpp.gltransfer
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 64, Proposition 9.2
---

# 9.2 — Transfer to real and quaternionic general linear groups

**Statement.** Let $\mathbb F=\mathbb R$ or $\mathbb H$. Suppose $X$ is an irreducible Hermitian $\mathrm{GL}(n,\mathbb F)$-module of real infinitesimal character $\Lambda$ with no proper weakly good realization. Fix a lowest type $V_\mu$ and normalize positively there. If consecutive entries of the decreasing arrangement of $\Lambda$ differ by more than one, some $V_\tau\subset V_\mu\otimes W_{\mathbb F}(n)$ satisfies $q_X(\tau)>0$.

**Proof.** Separate the complex general linear factors and the residual factors. If all their spectral gaps satisfy the bounds of [Lemma 9.1](../../../paper/09.md#L11), the ambient gap gives a proper good-range realization. Otherwise transfer the negative index by [Theorem 2.3](../../../paper/02.md#L35). For $\mathbb H$ use the extremal compact change and for $\mathbb R$ use the horizontal two-strip rule, including the column-length boundary. The factor and occurrence calculations are on pp. 64–66. $\square$

## Lean verification

The required tensor occurrence concerns the original compact group and the chosen lowest type. Passage to the connected group is a separate argument.
