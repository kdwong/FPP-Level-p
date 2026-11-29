---
id: classical_fpp.result_11_2
title: Corollary 11.2 — Finite central quotients of products
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section11
topics:
- ClassicalFPP.Section11
uses:
- classical_fpp.result_1_1
- classical_fpp.result_11_1
- classical_fpp.products
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 38–39, Corollary 11.2
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The lowest types of the product are precisely the products of the factor minima; the sign of the product
    normalization may interchange the two witnesses.
---

# Finite central quotients of products

**Statement.** Let $G_0$ be a finite central quotient of a finite product of connected linear groups with simple classical real Lie algebras. For every irreducible Hermitian Harish–Chandra module of real infinitesimal character, under the exclusion of proper weakly good realizations in [[node:classical_fpp.result_1_1|Theorem 1.1]], a simple-coroot violation implies both signs on $X_{\leq\mathfrak p}$.

**Proof plan.**

1. By [[node:classical_fpp.result_11_1|Lemma 11.1]] work on the product. A simple coroot violates the bound in one factor. A proper weakly good realization there, tensored with the unchanged modules on the other factors, realizes the product: its nilradical has exactly the roots of the chosen factor, so their shifted pairings remain nonnegative. Apply [[node:classical_fpp.result_1_1|Theorem 1.1]] on that factor. Tensor its two witnesses with the same nonisotropic lowest-type vector in each other factor. The common nonzero real product of their diagonal values preserves opposition of signs, and the product compact type lies in the tested subspace. Descend the witnesses.

**Verification required.** The lowest types of the product are precisely the products of the factor minima; the sign of the product normalization may interchange the two witnesses.

**Direct dependencies.** [[node:classical_fpp.result_1_1|Theorem 1.1]], [[node:classical_fpp.result_11_1|Lemma 11.1]], [[node:classical_fpp.products|Irreducible modules and signatures on products]].

Proposed declaration · `ClassicalFPP.firstLevel_indefinite_product`. The Lean proof is outstanding.

Manuscript pp. 38–39. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/11.md#result-11-2).
