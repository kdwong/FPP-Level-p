---
id: classical_fpp.result_3_2
title: Lemma 3.2 — An inward witness on a single parallelogram
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section03
topics:
- ClassicalFPP.Section03
uses:
- classical_fpp.result_2_1
- classical_fpp.result_2_4
- classical_fpp.result_2_6
- classical_fpp.result_2_8
- classical_fpp.rankone
- classical_fpp.unitary
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 7–8, Lemma 3.2
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The restriction to the prescribed diagonal-torus fiber is essential to the list of angular weights. If
    some fixed exponent is zero, the negative vector must belong to the constituent selected by $\delta$.
---

# An inward witness on a single parallelogram

**Statement.** For a single parallelogram in $U(r,r)$ let the chosen lowest type be $\delta=((a+1)^r\mid a^r)$ and let $x_i\ge0$ be its paired exponents. Suppose all $x_i>1/2$, or suppose that a nonempty set $H$ satisfies $x_i>1$ and $x_i-x_j>1$ for every $i\in H$, $j\notin H$ (the inequality $x_i>1$ applies to each $i\in H$). Then the form positive on $\delta$ takes a negative value on $\tau=((a+1)^{r-1},a\mid a+1,a^{r-1})$.

**Proof plan.**

1. Move the indices in $H$ by one common real twist; in the first alternative take $H$ to be the whole index set. The character $\delta$ occurs once and $\delta\otimes\mathfrak p^-=\tau$. Fix the tempered summand at zero by its copy of $\delta$.
2. Write $\tau\otimes\delta^{-1}=\operatorname{Hom}(\mathbb C^r,\mathbb C^r)$ for the two compact rows. Its multiplicity vectors for the diagonal inducing torus are the diagonal matrix units $E_{ii}$. At a two-line exchange only the trivial and adjoint $SU(2)$-types can contribute. The adjoint scalar has its only positive zero at $x_i\pm x_j=1$. All varying exchanges lie strictly beyond this value.
3. At a moving end the circle differences are $+1$ and $-1$ on the contributing diagonal units; their transition is invertible for $2(x_i+v)>0$. The linear moving term on $\mathfrak p^-$ is proportional to $\sum_{i\in H}E_{ii}\ne0$. Apply [[node:classical_fpp.result_2_8|Theorem 2.8]]; Hermiticity follows from the inner Cartan involution.

**Verification required.** The restriction to the prescribed diagonal-torus fiber is essential to the list of angular weights. If some fixed exponent is zero, the negative vector must belong to the constituent selected by $\delta$.

**Direct dependencies.** [[node:classical_fpp.result_2_1|Lemma 2.1]], [[node:classical_fpp.result_2_4|Remark 2.4]], [[node:classical_fpp.result_2_6|Lemma 2.6]], [[node:classical_fpp.result_2_8|Theorem 2.8]], [[node:classical_fpp.rankone|Rank-one normalized transitions]], [[node:classical_fpp.unitary|Directional signatures for unitary groups]].

Proposed declaration · `ClassicalFPP.parallelogram_inward_negative_type`. The Lean proof is outstanding.

Manuscript pp. 7–8. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/03.md#result-3-2).
