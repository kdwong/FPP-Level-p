---
id: classical_fpp.result_2_4
title: Theorem 2.4 — Hermiticity and the Cartan twist
kind: theorem
status: staged
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.external_hermitian_statement
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 5, Theorem 2.4
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.HCHermitianCriterion
  declarations:
  - ClassicalFPP.ABPTV.HermitianCriterionStatement
---

# 2.4 — Hermiticity and the Cartan twist

**Statement.** For an irreducible module $X$ with real infinitesimal character, $X$ is Hermitian if and only if $X\simeq X^\theta$. In particular this holds if $\theta=\operatorname{Ad}(k)$ for some $k\in K$.

**Reference.** [DM, Lemma 2.4], cited on p. 5. In the inner case the action of $k$ intertwines the representation and its twist.

## Lean verification

This is a cited input. Its real infinitesimal character hypothesis is not a premise of [Theorem 2.3](../../../paper/02.md#L35).

[`HermitianCriterionStatement`](../../../../../lean/AlgebraicFPP/HCHermitianCriterion.lean#L33)
