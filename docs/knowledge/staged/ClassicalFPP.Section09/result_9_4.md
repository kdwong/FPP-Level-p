---
id: classical_fpp.result_9_4
title: Lemma 9.4 — Two-plane exchange and genuine two-plane end
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section09
topics:
- ClassicalFPP.Section09
uses:
- classical_fpp.result_2_2
- classical_fpp.result_2_3
- classical_fpp.result_2_5
- classical_fpp.rankone
- classical_fpp.branching
- classical_fpp.spin
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 31–32, Lemma 9.4
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Justify each fiber projection, including the derived residual-spin term and both orientations. This is
    the isotropic two-plane end, distinct from the minimal-series one-line end of 9.1.
---

# Two-plane exchange and genuine two-plane end

**Statement.** For $D_L|\det|^x,D_K|\det|^y$ with $L\ge K\ge2$, the exchange transition $(L,K)\to(L+1,K-1)$ has constant $(L-K+2)/2$ in $x-y$; simultaneous reversal of the second compact coordinate gives the other orientation. On the lowest local type the normalized maps are mutually inverse. For the isotropic two-plane parabolic of $\operatorname{Spin}_0(2,2b+1)$ with $D_k|\det|^x$, residual spin, and $2\le k\le2b+1$, the transition $(k-1/2,S)\to(k+1/2,S)$ has constant $k/2$.

**Proof plan.**

1. In the exchange calculation write the two $\mathrm{SU}(2)$ spins of $(A,B)$ as $(A+B)/2,(A-B)/2$. Verify multiplicity one and nonzero multiplication; compute $\frac14[C(L+1,K-1)-C(L,K)]$ for $C(A,B)=A(A+2)+B^2$ after establishing the differential-action formula.
2. For the two-plane end, prove both fibers occur once and the source minimizes the shifted compact norm. On an isotropic basis of the paired planes evaluate the projected action on a spinor of plane weight $-1/2$. The compact rotations contribute $(k-1)/2$, the split scalar contributes $x+b$, and the $2b-1$ residual Clifford terms each contribute $-1/2$. The sum is $x+k/2$. Compare at $x$ and $-x$.

**Verification required.** Justify each fiber projection, including the derived residual-spin term and both orientations. This is the isotropic two-plane end, distinct from the minimal-series one-line end of 9.1.

**Direct dependencies.** [[node:classical_fpp.result_2_2|Lemma 2.2]], [[node:classical_fpp.result_2_3|Lemma 2.3]], [[node:classical_fpp.result_2_5|Lemma 2.5]], [[node:classical_fpp.rankone|Rank-one normalized transitions]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]], [[node:classical_fpp.spin|Compact spinors and Clifford multiplication]].

Proposed declaration · `ClassicalFPP.spinTwoPlaneTransitionConstants`. The Lean proof is outstanding.

Manuscript pp. 31–32. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/09.md#result-9-4).
