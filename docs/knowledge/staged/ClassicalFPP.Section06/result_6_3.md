---
id: classical_fpp.result_6_3
title: Lemma 6.3 — Line, plane, and holomorphic-end transitions
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section06
topics:
- ClassicalFPP.Section06
uses:
- classical_fpp.result_2_2
- classical_fpp.result_2_3
- classical_fpp.result_2_4
- classical_fpp.rankone
- classical_fpp.branching
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 15–16, Lemma 6.3
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Prove local multiplicity one and nonzero evaluation for each nontrivial transition. Fix the possible constant
    sign in opposite-parabolic comparisons only where the sign itself is used.
---

# Line, plane, and holomorphic-end transitions

**Statement.** In the compact-picture normalization of [[node:classical_fpp.result_2_3|Lemma 2.3]] the two-real-line exchange has its sole positive zero up to angular degree two at $u=1$ on degree two; opposite parities allow only degree one. For $D_k|\det|^t$ exchanged with a real character of exponent $x$, $k\ge2$, the $k$ to $k+1$ transition has constant $(k+1)/2$ in $u=x-t$. At the $\mathrm{Sp}(2m+2,\mathbb R)$ end, put $A=m+1$ and let $H_m$ have lowest type $\det^A$, with $H_0=1$. For inducing datum $\mathrm{sgn}^{A-1}|\cdot|^x\boxtimes H_m$, the transition $(A^m,A-1)\to(A+1,A^m)$ has constant $A$.

**Proof plan.**

1. Apply the circle raising coefficient $(u+j+1)/2$ for two lines, with the parity of the inducing character imposed.
2. For the plane exchange use the orthogonal tensor Casimir on angular degrees $2$ and $k$. Its eigenvalue on degree $k+1$ is $2-k$; the half-density term is $3/2$, giving $3/2-(2-k)/2=(k+1)/2$. The derived plane term has weight of absolute value $k+2$ and vanishes after projection. A lowered highest vector has a nonzero $(0,k)$ component.
3. For the end factor use the unitary tensor Casimir $\Omega$. Its eigenvalues are $2A$ on the Cartan component and $A-1$ on the target. Interlacing excludes the derived Levi contribution. The compact and half-density terms give $\Omega+1$ and the target projection evaluated at the active squared axis is $2\varphi(w)/(A+1)$. For $m=0$ use the circle formula.

**Verification required.** Prove local multiplicity one and nonzero evaluation for each nontrivial transition. Fix the possible constant sign in opposite-parabolic comparisons only where the sign itself is used.

**Direct dependencies.** [[node:classical_fpp.result_2_2|Lemma 2.2]], [[node:classical_fpp.result_2_3|Lemma 2.3]], [[node:classical_fpp.result_2_4|Remark 2.4]], [[node:classical_fpp.rankone|Rank-one normalized transitions]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]].

Proposed declaration · `ClassicalFPP.splitSymplectic_local_transition_constants`. The Lean proof is outstanding.

Manuscript pp. 15–16. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/06.md#result-6-3).
