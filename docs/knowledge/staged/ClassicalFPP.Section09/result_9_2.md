---
id: classical_fpp.result_9_2
title: Proposition 9.2 — First-level transfer for real and quaternionic general linear groups
kind: proposition
status: staged
primary_topic: ClassicalFPP.Section09
topics:
- ClassicalFPP.Section09
uses:
- classical_fpp.result_2_3
- classical_fpp.result_9_1
- classical_fpp.gltransfer
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 31, Proposition 9.2
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Track the detecting compact type through induction and restriction with the relevant real or quaternionic
    character.
---

# First-level transfer for real and quaternionic general linear groups

**Statement.** Let $\mathbb F=\mathbb R$ or $\mathbb H$ and $G=\mathrm{GL}(n,\mathbb F)$. Write $W_{\mathbb F}(s)$ for the complexification of the real space of traceless self-adjoint $s$-by-$s$ matrices over $\mathbb F$, with the conjugation action of the maximal compact subgroup. Let $X$ be an irreducible Hermitian Harish-Chandra module with dominant real infinitesimal character $\Lambda$, admitting no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. Fix a lowest type $V_\mu$ of $X$. If $\Lambda_i-\Lambda_{i+1}>1$ for some adjacent coordinates, then some irreducible constituent $V_\tau$ of $V_\mu\otimes W_{\mathbb F}(n)$ has a negative vector in $X[\tau]$ relative to $V_\mu$.

**Proof plan.**

1. Use the lowest-type correspondence to extract the twisted spherical complex factors and the residual factors. If all satisfy their gap bounds, separate the ambient lists by a compact noncentral element and obtain proper good-range induction.
2. For a violating factor transfer its negative index. Verify the extremal compact change over $\mathbb H$ and the horizontal two-strip rule over $\mathbb R$, including the boundary on the lengths of the first two columns.

**Verification required.** Track the detecting compact type through induction and restriction with the relevant real or quaternionic character.

**Direct dependencies.** [[node:classical_fpp.result_2_3|External theorem 2.3]], [[node:classical_fpp.result_9_1|Lemma 9.1]], [[node:classical_fpp.gltransfer|General linear transfer and tempered irreducibility]].

[Paper, p. 31](../../../../paper/FPP_Classical_Revised.pdf#page=31) · [TeX source, line 1691](../../../../paper/FPP_Classical_Revised.tex#L1691).
