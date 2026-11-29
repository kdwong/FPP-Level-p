---
id: classical_fpp.forms
title: Invariant Hermitian forms and their restrictions
kind: lemma
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.pair
- classical_fpp.compact
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 2–6
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: ABPTV supplies the invariance predicate. Prove the restriction and uniqueness statements for the modules
    of this preprint.
---

# Invariant Hermitian forms and their restrictions

**Statement.** A Hermitian form $H$ is invariant if $K_0$ acts by isometries and $H(\pi(Y)u,v)+H(u,\pi(Y)v)=0$ for $Y\in\mathfrak g_0$. If $H$ is nondegenerate then inequivalent compact types are orthogonal and $H$ is nondegenerate on every full isotypic space.

**Proof plan.**

1. Use a positive compact form on each $V_\tau$. Schur's lemma identifies the Gram form on an isotypic space with a form on its multiplicity space tensored with the positive compact form. Orthogonality and the isotypic decomposition give nondegeneracy. On an irreducible Harish–Chandra module prove uniqueness of an invariant nonzero Hermitian form up to a nonzero real scalar, using the admissible Schur lemma.

**Verification required.** ABPTV supplies the invariance predicate. Prove the restriction and uniqueness statements for the modules of this preprint.

**Direct dependencies.** [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]], [[node:classical_fpp.compact|Exact compact multiplicities]].

Proposed declaration · `ClassicalFPP.isotypic_nondegenerate`. The Lean proof is outstanding.
