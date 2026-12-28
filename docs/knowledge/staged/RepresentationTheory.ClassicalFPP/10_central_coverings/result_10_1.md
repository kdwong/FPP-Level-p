---
id: classical_fpp.result_10_1
title: Lemma 10.1 — Finite central coverings
kind: lemma
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_1
- classical_fpp.result_2_3
- classical_fpp.central_descent_core
- classical_fpp.cohom
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 67, Lemma 10.1
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CentralDescent
  declarations:
  - ClassicalFPP.centralKernel_descent
---

# 10.1 — Finite central coverings

**Statement.** Let $\pi:G_1\to G_2$ be a finite central covering of connected semisimple groups. For an irreducible Hermitian module $X$ of $G_2$, inflation preserves $X_{\leq\mathfrak p}$ and its form. Moreover $X$ admits a realization by weakly good cohomological induction from a proper $\theta$-stable parabolic if and only if $\pi^*X$ does.

**Proof.** The kernel $Z$ acts trivially on the adjoint representation, so inflation preserves the lowest weights, tensor constituents and full isotypic spaces. For a simple inducing module $Y$ upstairs, $Z$ acts on every term of the induction complex by the central character of $Y$. If the induced object is $\pi^*X$, it is nonzero and this character is trivial. Hence $Y$ descends. Inflation identifies the complexes for descending data, proving both directions. The parabolic and the weakly good inequalities depend only on the Lie algebra. $\square$

## Lean verification

The abstract descent argument requires compatibility of the induction complexes with inflation and descent of the simple inducing datum, also on weakly good walls.

[`centralKernel_descent`](../../../../../lean/ClassicalFPP/CentralDescent.lean#L29)
