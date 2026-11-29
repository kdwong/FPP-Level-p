---
id: classical_fpp.result_4_2
title: Proposition 4.2 — The real and quaternionic general linear groups
kind: proposition
status: staged
primary_topic: ClassicalFPP.Section04
topics:
- ClassicalFPP.Section04
uses:
- classical_fpp.result_4_1
- classical_fpp.gltransfer
- classical_fpp.cohom
- classical_fpp.branching
- classical_fpp.roots
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 10–11, Proposition 4.2
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Tie the shifted lists, proper compact parabolic, and transferred types to the same original irreducible
    module. Vogan's signature inequality is stated for his specified relatively small compact types.
---

# The real and quaternionic general linear groups

**Statement.** Let $\mathbb F=\mathbb R$ or $\mathbb H$. Let $X$ be an irreducible Hermitian $GL(n,\mathbb F)$-module with real infinitesimal character, specified lowest type $V_\mu$, and no proper weakly good realization. If the dominant type-A coordinates of the infinitesimal character have $\Lambda_i-\Lambda_{i+1}>1$, then the form positive on $V_\mu$ has a negative vector on a compact type in $V_\mu\otimes W_{\mathbb F}(n)$.

**Proof plan.**

1. Use Vogan's correspondence to obtain spherical factors after distinguished unitary twists. For a complex block indexed by $k$, put $T_k$ equal to the half-exponents. Its ambient lists are $T_k\pm(k-1)/2$ over $\mathbb R$ and $T_k\pm(k+1)/2$ over $\mathbb H$. The real residual lists are $S_0,S_1$ indexed by parity; the quaternionic residual lists are $S\pm1/2$.
2. If all factors obey [[node:classical_fpp.result_4_1|Lemma 4.1]]'s bound, gaps within the $T_k$ and $S_\epsilon$ are at most one, and those in $S$ are at most two. The union $(S+1/2)\cup(S-1/2)$ then has gaps at most one. At an ambient gap midpoint $h\ge0$ use $f(t)=\mathbf1_{t>h}-\mathbf1_{t<-h}$. It is constant on each list; Hermitian symmetry makes $f(\Lambda)$ a noncentral compact element. Its parabolic contains Vogan's parabolic and $f(\Lambda_i)>f(\Lambda_j)$ implies $\Lambda_i>\Lambda_j$. Induction in stages identifies the resulting nonzero induced module with $X$ in the good range. The strict pairings are nonnegative, giving the excluded proper weakly good realization.
3. Apply [[node:classical_fpp.result_4_1|Lemma 4.1]] to a violating factor. Use Vogan, [Corollary 9.4](https://doi.org/10.1007/BF01394418) and [Proposition 10.2(b)](https://doi.org/10.1007/BF01394418), to transfer a positive negative index to its corresponding ambient compact type. The weight change on a complex factor is $e_i-e_j$ for equal rows; on a quaternionic residual factor it raises the first two zero coordinates; on a real residual factor of trivial chosen parity the new partition is $(\gamma,2,1^{q_1})$.
4. Verify tensor occurrence by the extremal-weight theorem over $\mathbb H$ and the orthogonal Pieri rule over $\mathbb R$. Apply the determinant twist when needed and include the two-column boundary case; the changed type excludes the scalar summand of the symmetric square.

**Verification required.** Tie the shifted lists, proper compact parabolic, and transferred types to the same original irreducible module. Vogan's signature inequality is stated for his specified relatively small compact types.

**Direct dependencies.** [[node:classical_fpp.result_4_1|Lemma 4.1]], [[node:classical_fpp.gltransfer|General linear transfer and tempered irreducibility]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]], [[node:classical_fpp.roots|The classical root inequalities]].

Proposed declaration · `ClassicalFPP.real_quaternionic_gl_first_level`. The Lean proof is outstanding.

Manuscript pp. 10–11. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/04.md#result-4-2).
