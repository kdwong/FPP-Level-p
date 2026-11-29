---
id: classical_fpp.result_2_1
title: Lemma 2.1 — The Hermitian-dual criterion
kind: lemma
status: staged
primary_topic: ClassicalFPP.Section02
topics:
- ClassicalFPP.Section02
uses:
- classical_fpp.pair
- classical_fpp.forms
- classical_fpp.character
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 3, Lemma 2.1
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: In the outer cases the assertion requires an isomorphism of the selected irreducible constituent with its
    twist. Equality of infinitesimal characters alone does not give this isomorphism.
---

# The Hermitian-dual criterion

**Statement.** Let $X$ be an irreducible Harish–Chandra module with real infinitesimal character. If $X$ is isomorphic to its twist by the Cartan involution $\theta$, then $X$ admits a nondegenerate invariant Hermitian form. In particular this holds if $\theta=\operatorname{Ad}(k)$ for some $k\in K$.

**Proof plan.**

1. Use the equivalence between the Hermitian dual and the $\theta$-twist for real infinitesimal character, in the form of Davis–Mason-Brown, [Lemma 2.4](https://arxiv.org/abs/2411.01372).
2. Apply the equivalence to a specified isomorphism. For an inner Cartan involution, the action of $k$ gives this isomorphism.

**Verification required.** In the outer cases the assertion requires an isomorphism of the selected irreducible constituent with its twist. Equality of infinitesimal characters alone does not give this isomorphism.

**Direct dependencies.** [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]], [[node:classical_fpp.forms|Invariant Hermitian forms and their restrictions]], [[node:classical_fpp.character|Real infinitesimal character]].

Named external input · `ClassicalFPP.hermitian_of_cartanTwist_isomorphic`. The Lean proof is outstanding.

Manuscript pp. 3. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/02.md#result-2-1).
