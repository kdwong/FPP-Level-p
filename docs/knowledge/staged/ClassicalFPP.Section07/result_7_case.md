---
id: classical_fpp.result_7_case
title: Conclusion 7.case — genuine representations of $G=\mathrm{Spin}_0(P,Q)$
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section07
topics:
- ClassicalFPP.Section07
uses:
- classical_fpp.result_2_4
- classical_fpp.result_3_10
- classical_fpp.result_3_11
- classical_fpp.result_3_12
- classical_fpp.result_7_2
- classical_fpp.result_7_3
- classical_fpp.result_7_4
- classical_fpp.result_7_5
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 27, conclusion of Section 7
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Check all sorting operators on the selected orientation, the nonzero Clifford projection and the
    dominant ambient first-level type.
---

# genuine representations of $G=\mathrm{Spin}_0(P,Q)$

**Statement.** For genuine representations of $G=\mathrm{Spin}_0(P,Q)$, assume that $\operatorname{Lie}(G)$ is simple. Let $X$ be an irreducible Hermitian Harish-Chandra module with dominant real infinitesimal character $\Lambda$, admitting no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. Write $X_{\leq\mathfrak p}$ for the sum of the full isotypic spaces of the lowest $K$-types $V_\mu$ of $X$ and of the constituents of $V_\mu\otimes\mathfrak p$ occurring in $X$. If $\langle\Lambda,\alpha^\vee\rangle>1$ for some simple root $\alpha$, then the invariant form is indefinite on $X_{\leq\mathfrak p}$.

**Proof plan.**

1. In the exceptional datum write $l_i$ for the plane degrees, $h$ for the upper endpoint of the gap, and $S$ for the compact spin factor. [[node:classical_fpp.result_7_3|Lemma 7.3]] gives $$I=\{i:x_i\ge(l_i-1)/2+h\},\qquad k_0=\min_{i\in I}l_i,\qquad U=V_\lambda\boxtimes S,\quad V_\tau=V_{\lambda+e_j}\boxtimes S,$$ where $\lambda_i=l_i-\tfrac12$ and $j$ is a moving index of degree $k_0$, placed first among its equals. Prove $[S(v):U]=1$ for the induced family and $\Phi_zP_\tau\ne0$ by odd Clifford multiplication.
2. Use partial sums of the plane weights to exclude all additional exchange types except $(L+1,\pm(K-1))$ with $L=k_0$. Compare the local parameters with the constants of [[node:classical_fpp.result_7_4|Lemma 7.4]].
3. Prove regularity of sorting in both orders and preservation of the selected orientation through simultaneous equalities; then apply [[node:classical_fpp.result_3_12|Theorem 3.12]].

**Verification required.** Check all sorting operators on the selected orientation, the nonzero Clifford projection and the dominant ambient first-level type.

**Direct dependencies.** [[node:classical_fpp.result_2_4|External theorem 2.4]], [[node:classical_fpp.result_3_10|Lemma 3.10]], [[node:classical_fpp.result_3_11|Lemma 3.11]], [[node:classical_fpp.result_3_12|Theorem 3.12]], [[node:classical_fpp.result_7_2|Proposition 7.2]], [[node:classical_fpp.result_7_3|Lemma 7.3]], [[node:classical_fpp.result_7_4|Lemma 7.4]], [[node:classical_fpp.result_7_5|Lemma 7.5]].

[Paper, p. 27](../../../../paper/FPP_Classical_Revised.pdf#page=27) · [TeX source, line 1495](../../../../paper/FPP_Classical_Revised.tex#L1495).
