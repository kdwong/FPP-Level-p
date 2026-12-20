---
id: classical_fpp.products
title: Irreducible modules and signatures on products
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.pair
- classical_fpp.compact
- classical_fpp.forms
- classical_fpp.cohom
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 30, Corollary 10.2, finite central quotients of products
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: One moves a single factor by a first noncompact type. The other factors supply fixed nonisotropic vectors
    on their lowest types.
---

# Irreducible modules and signatures on products

**Statement.** Let $G=\prod_{i=1}^rG_i$ and let $X$ be an irreducible admissible Hermitian Harish–Chandra module for $G$. There are irreducible Hermitian $G_i$-Harish–Chandra modules $X_i$, invariant Hermitian forms $h_i$ on $X_i$, and $c\in\mathbb R^\times$ such that
$$
X\simeq\boxtimes_i X_i,\qquad h_X=c\bigotimes_i h_i,\qquad
[X:\boxtimes_i\tau_i]=\prod_i[X_i:\tau_i].
$$
The squared shifted norm on compact weights is a sum of the squared norms of the factors with positive coefficients. Hence $\mathcal L(X)=\prod_i\mathcal L(X_i)$.

**Proof plan.**

1. Use admissibility and the isotypic decomposition to establish the external-product classification and its uniqueness. Apply Hermitian duality factorwise. Identify the noncompact tangent representation with the sum of the factor tangent representations. Verify cohomological induction with one parabolic factor and the other full factors.

**Verification required.** One moves a single factor by a first noncompact type. The other factors supply fixed nonisotropic vectors on their lowest types.

**Direct dependencies.** [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]], [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.forms|Invariant Hermitian forms and their restrictions]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]].

Proposed declaration · `ClassicalFPP.product_externalTensor`. The Lean proof is outstanding.
