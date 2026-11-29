---
id: classical_fpp.result_6_6
title: Proposition 6.6 — Moving trivial characters in the enlarged residual factor
kind: proposition
status: staged
primary_topic: ClassicalFPP.Section06
topics:
- ClassicalFPP.Section06
uses:
- classical_fpp.result_6_2
- classical_fpp.result_6_3
- classical_fpp.result_6_5
- classical_fpp.result_2_6
- classical_fpp.result_2_8
- classical_fpp.branching
- classical_fpp.bottom
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 17–18, Proposition 6.6
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Treat $N=1$, an empty collection of planes, and a tempered equality. The strict bound on the two largest
    entries excludes two simultaneous raises; the plateau maximality gives ambient dominance of the detected type.
---

# Moving trivial characters in the enlarged residual factor

**Statement.** With $E\ne\varnothing$ as in §6.2, suppose every moving line is trivial before the enlargement of [[node:classical_fpp.result_6_5|Lemma 6.5]]. Then the ambient first level is indefinite.

**Proof plan.**

1. Set $A=m+1$, $R=s+q$, and let $k_i$ be the plane degrees, equal to $2$ on the original planes and to $2\gamma_i+1$ on the added ones. Removing the enlarged shift gives $\eta=(A^{m+R+j},(A-1)^b,A-k_1,\ldots,A-k_R)$, with end factor $H_m$. Establish $x>A$, $x\pm t_i>(k_i+1)/2$, and $x\pm y>1$ for the moving exponent $x$ and fixed plane and line exponents $t_i,y$.
2. Restrict to the Pieri constituents $\tau\subset V_\eta\otimes\operatorname{Sym}^2\mathbb C^N$ with $\tau_1\le A+1$. For $N\ge2$ they satisfy $\tau_1+\tau_2\le2A+1$. The total-weight count forces exactly one raise: $(1,1)$ on a plane or $2$ on a line of parity $A-1$. For the source the extremal fiber occurs once.
3. At a line--plane exchange only degrees $k,k+1$ occur; at an end the interlacing entries are $(A+r,A^{m-1},A-s')$ with the raise either inside or outside. Verify the one-line end when $m=0$. [[node:classical_fpp.result_6_3|Lemma 6.3]] gives injectivity. To find a target use $\Phi_z(\Omega-2A)(e_i^2\otimes w)=2c(\xi_i-A)\varphi(w)$, with $c\ne0$ and $\xi_i\equiv A-1\pmod2$ on the active axis. The omitted Cartan component has eigenvalue $2A$. Restore the exterior shift and apply [[node:classical_fpp.result_2_8|Theorem 2.8]].

**Verification required.** Treat $N=1$, an empty collection of planes, and a tempered equality. The strict bound on the two largest entries excludes two simultaneous raises; the plateau maximality gives ambient dominance of the detected type.

**Direct dependencies.** [[node:classical_fpp.result_6_2|Lemma 6.2]], [[node:classical_fpp.result_6_3|Lemma 6.3]], [[node:classical_fpp.result_6_5|Lemma 6.5]], [[node:classical_fpp.result_2_6|Lemma 2.6]], [[node:classical_fpp.result_2_8|Theorem 2.8]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]], [[node:classical_fpp.bottom|Signature on the selected bottom layer]].

Proposed declaration · `ClassicalFPP.splitSymplectic_movingTrivial_firstLevel_negative`. The Lean proof is outstanding.

Manuscript pp. 17–18. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/06.md#result-6-6).
