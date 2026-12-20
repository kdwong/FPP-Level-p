---
id: classical_fpp.result_10_2
title: Corollary 10.2 — Finite central quotients of products
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section10
topics:
- ClassicalFPP.Section10
uses:
- classical_fpp.result_1_1
- classical_fpp.result_2_1
- classical_fpp.result_10_1
- classical_fpp.products
- classical_fpp.first_level_core
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 33, Corollary 10.2
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: Identify the factorization of the representations, of their normalized forms and of their lowest
    types, and tensor the excluded realization with the other factors.
---

# Finite central quotients of products

**Statement.** Let $G=(\prod_{i=1}^tG_i)/Z$, where each $G_i$ is a connected linear group with simple classical real Lie algebra and $Z$ is finite and central. Let $X$ be an irreducible Hermitian Harish-Chandra module with dominant real infinitesimal character $\Lambda$, admitting no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. Write $X_{\leq\mathfrak p}$ for the sum of the full isotypic spaces of the lowest $K$-types $V_\mu$ of $X$ and of the constituents of $V_\mu\otimes\mathfrak p$ occurring in $X$. If a simple coroot pairs with $\Lambda$ by more than one, the invariant form is indefinite on $X_{\leq\mathfrak p}$.

**Proof plan.**

1. Inflate to the product and factor both the module and its invariant form. A proper weakly good realization of the violating factor would induce one on the product.
2. Write $h=c\bigotimes_j h_j$. For opposite-sign first-level vectors $v_\pm$ in factor $i$, choose fixed nonisotropic lowest-type vectors $w_j$ in all other factors. The resulting tensors $u_\pm$ lie in the first level and satisfy $$h(u_\pm,u_\pm)=c\,h_i(v_\pm,v_\pm)\prod_{j\ne i}h_j(w_j,w_j).$$ The common nonzero factor preserves opposition of signs under descent.

**Verification required.** Identify the factorization of the representations, of their normalized forms and of their lowest types, and tensor the excluded realization with the other factors.

**Existing declarations.** `ClassicalFPP.indefinite_firstLevel_of_witnesses`.

**Direct dependencies.** [[node:classical_fpp.result_1_1|Theorem 1.1]], [[node:classical_fpp.result_2_1|Definition 2.1]], [[node:classical_fpp.result_10_1|Lemma 10.1]], [[node:classical_fpp.products|Irreducible modules and signatures on products]], [[node:classical_fpp.first_level_core|Opposite signs on two full isotypic spaces]].

[Paper, p. 33](../../../../paper/FPP_Classical_Revised.pdf#page=33) · [TeX source, line 1800](../../../../paper/FPP_Classical_Revised.tex#L1800).
