---
id: classical_fpp.matrix
title: Constant rank and Hermitian inertia
kind: lemma
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses: []
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 5–6
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: ABPTV's constant-rank positive-semidefinite theorem suffices for some sign implications. Derive full inertia
    when the paper asserts both indices.
---

# Constant rank and Hermitian inertia

**Statement.** For a continuous family of nonsingular Hermitian matrices of a fixed finite size the two inertia indices are locally constant. If a family of possibly singular forms has constant rank, the quotient by its radical has locally constant inertia. If $C$ is injective on $\operatorname{im}B$, then $\operatorname{rank}(CB)=\operatorname{rank}B$.

**Proof plan.**

1. At a fixed parameter choose a complement of the radical on which the Gram matrix is invertible. Its determinant stays nonzero nearby, and constant rank makes this subspace represent the quotient. Separate positive and negative eigenvalues of its nonsingular matrix by continuity. Apply connectedness of the ray.

**Verification required.** ABPTV's constant-rank positive-semidefinite theorem suffices for some sign implications. Derive full inertia when the paper asserts both indices.

Proposed declaration · `ClassicalFPP.inertia_locallyConstant`. The Lean proof is outstanding.
