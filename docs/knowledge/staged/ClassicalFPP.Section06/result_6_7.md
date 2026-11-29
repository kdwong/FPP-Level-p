---
id: classical_fpp.result_6_7
title: Theorem 6.7 — First-level indefiniteness for the split symplectic group
kind: theorem
status: staged
primary_topic: ClassicalFPP.Section06
topics:
- ClassicalFPP.Section06
uses:
- classical_fpp.result_6_2
- classical_fpp.result_6_4
- classical_fpp.result_6_6
- classical_fpp.level
- classical_fpp.forms
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 18, Theorem 6.7
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The two alternatives concern the character parities before enlargement. Conclude on the actual irreducible
    module, including the split rank-one case.
---

# First-level indefiniteness for the split symplectic group

**Statement.** Let $X$ be an irreducible Hermitian Harish--Chandra module of $\mathrm{Sp}(2n,\mathbb R)$ with real infinitesimal character outside the fundamental parallelepiped. If $X$ admits no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic, its invariant form takes both signs through the first noncompact level.

**Proof plan.**

1. If the conclusion fails, normalize the form to be positive on the full isotypic subspaces through the first level. In type C a terminal violation gives a gap after adjoining zero.
2. [[node:classical_fpp.result_6_2|Lemma 6.2]] supplies a moving real line. If a moving sign character occurs use [[node:classical_fpp.result_6_4|Proposition 6.4]]; otherwise use [[node:classical_fpp.result_6_6|Proposition 6.6]]. Each produces an ambient negative vector relative to the chosen lowest type.

**Verification required.** The two alternatives concern the character parities before enlargement. Conclude on the actual irreducible module, including the split rank-one case.

**Direct dependencies.** [[node:classical_fpp.result_6_2|Lemma 6.2]], [[node:classical_fpp.result_6_4|Proposition 6.4]], [[node:classical_fpp.result_6_6|Proposition 6.6]], [[node:classical_fpp.level|All lowest types and their first noncompact level]], [[node:classical_fpp.forms|Invariant Hermitian forms and their restrictions]].

Proposed declaration · `ClassicalFPP.splitSymplectic_outsideFPP_indefinite`. The Lean proof is outstanding.

Manuscript pp. 18. [Paper entry](https://github.com/kdwong/FPP-Level-p/blob/main/docs/knowledge/paper/06.md#result-6-7).
