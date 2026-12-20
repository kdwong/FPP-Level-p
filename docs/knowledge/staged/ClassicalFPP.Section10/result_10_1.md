---
id: classical_fpp.result_10_1
title: Lemma 10.1 — Invariance under finite central coverings
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section10
topics:
- ClassicalFPP.Section10
uses:
- classical_fpp.result_2_1
- classical_fpp.result_2_3
- classical_fpp.central_descent_core
- classical_fpp.cohom
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 33, Lemma 10.1
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The abstract descent lemmas apply once central action on cohomological induction and descent of
    the irreducible inducing datum have been identified, including on a weakly good wall.
---

# Invariance under finite central coverings

**Statement.** Let $\pi:G_1\to G_2$ be a finite central covering of connected semisimple groups and $X$ an irreducible Hermitian Harish-Chandra module for $G_2$. Write $X_{\leq\mathfrak p}$ for the sum of the full isotypic spaces of the lowest $K$-types $V_\mu$ of $X$ and of the constituents of $V_\mu\otimes\mathfrak p$ occurring in $X$. Inflation along $\pi$ preserves $X_{\leq\mathfrak p}$ and its invariant form. The module $X$ is cohomologically induced in the weakly good range from a proper $\theta$-stable parabolic if and only if its inflation has such a realization.

**Proof plan.**

1. Put $D=\ker\pi$. The kernel acts trivially on each inflated compact type and on $\mathfrak p$. Consequently $$(\pi^*X)_{\leq\mathfrak p}=\pi^*(X_{\leq\mathfrak p}),\qquad \chi_D(R^S_{\mathfrak q}Z)=\chi_D(Z)$$ for every irreducible inducing datum $Z$ with nonzero induced module; the second equality uses the trivial action on the nilradical.
2. The Levi upstairs is the inverse image of the Levi downstairs. If the induced module descends, its trivial $D$-character forces $Z$ to descend. Conversely, inflation commutes with induction and preserves the root inequalities.

**Verification required.** The abstract descent lemmas apply once central action on cohomological induction and descent of the irreducible inducing datum have been identified, including on a weakly good wall.

**Existing declarations.** `ClassicalFPP.centralKernel_descent`, `ClassicalFPP.invariant_subspace_inflation_iff`, `ClassicalFPP.hermitian_invariance_inflation_iff`.

**Direct dependencies.** [[node:classical_fpp.result_2_1|Definition 2.1]], [[node:classical_fpp.result_2_3|External theorem 2.3]], [[node:classical_fpp.central_descent_core|Descent of representations and intertwining maps through a quotient]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]].

[Paper, p. 33](../../../../paper/FPP_Classical_Revised.pdf#page=33) · [TeX source, line 1771](../../../../paper/FPP_Classical_Revised.tex#L1771).
