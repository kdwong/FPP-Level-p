---
id: classical_fpp.result_7_3
title: Proposition 7.3 — Quaternionic residual deformation
kind: proposition
status: staged
primary_topic: ClassicalFPP.Section07
topics:
- ClassicalFPP.Section07
uses:
- classical_fpp.result_7_2
- classical_fpp.result_2_3
- classical_fpp.result_2_5
- classical_fpp.result_2_6
- classical_fpp.result_2_8
- classical_fpp.branching
- classical_fpp.bottom
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 21–23, Proposition 7.3
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Distinguish the spherical and weight-one end actions, including $m=0$. The finite list of active local
    types must contain every copy that contributes to the chosen global target.
---

# Quaternionic residual deformation

**Statement.** In [[node:classical_fpp.result_7_2|Proposition 7.2]] assume $m\le\ell$. Move a nonempty set of quaternionic lines of compact weights $k\in\{0,1\}$. Each fixed line of compact weight $l$ and exponent $y$ satisfies $y+(l+1)/2\le\ell$. On a moving line require $x>\ell+3/2$ when $k=0$ and $x>\max(\ell,1/2)$ when $k=1$. Some constituent of $U\otimes\mathfrak p_{\mathrm{res}}$ whose shifted highest weight is ambient bottom layer has a negative vector relative to $U$.

**Proof plan.**

1. If a moving weight-one line occurs, lower the last one of $\lambda$; otherwise raise its first zero. In both cases raise the first large-row zero. With $\epsilon=-1$ or $+1$ respectively, the minuscule rule gives the target and the complete zero strings ensure ambient dominance. Contract with the first primitive exterior column for $\epsilon=-1$ and wedge for $\epsilon=1$. The corresponding extremal tensor is nonzero, and distinct large-row axes prevent cancellation.
2. For the local $\mathrm{Sp}(2)$ highest weight $(A,B)$ in a line exchange, establish $k+l\le A+B\le k+l+1+\epsilon$, $|k-l|\le A-B\le k+l$, and $A+B\equiv k+l\pmod2$. Branching from $\operatorname{Spin}(5)$ to $\operatorname{Spin}(4)$ gives the interlacing conditions. Exterior prescribed fibers give the upper size bound. Enumerate the possible end types as well.
3. Compute the two quaternionic exchange thresholds $(l+4)/2$ and $(l+1)/2$ on the additional types for moving weights zero and one respectively, using the compact Casimir and nonzero multiplication projections. For the $\mathrm{Sp}(m+1,1)$ end the spherical threshold is $m+3/2$. At weight one derive the projected coefficient $(x+m)/2$ and the Hermitian scalar $(m-x)/(m+x)$. Check differences, sums, and end exponents strictly beyond their thresholds throughout the ray. The fixed central twist and the multiplicity-one source allow [[node:classical_fpp.result_2_8|Theorem 2.8]].

**Verification required.** Distinguish the spherical and weight-one end actions, including $m=0$. The finite list of active local types must contain every copy that contributes to the chosen global target.

**Direct dependencies.** [[node:classical_fpp.result_7_2|Proposition 7.2]], [[node:classical_fpp.result_2_3|Lemma 2.3]], [[node:classical_fpp.result_2_5|Lemma 2.5]], [[node:classical_fpp.result_2_6|Lemma 2.6]], [[node:classical_fpp.result_2_8|Theorem 2.8]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]].

Proposed declaration · `ClassicalFPP.quaternionicSymplectic_residual_firstLevel_negative`. The Lean proof is outstanding.

Manuscript pp. 21–23. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/07.md#result-7-3).
