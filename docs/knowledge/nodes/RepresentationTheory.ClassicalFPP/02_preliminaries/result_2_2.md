---
id: classical_fpp.result_2_2
title: Hypothesis 2.2 — Positivity on the first noncompact level
kind: definition
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_2_1
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 3, Hypothesis 2.2
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.Symplectic.Form
  declarations:
  - ClassicalFPP.ABPTV.InvariantHermitianForm.PositiveOnFirstNoncompactLevel
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Hypothesis 2.2 — Positivity on the first noncompact level

The invariant Hermitian form on $X$ is positive definite on $X_{\leq\mathfrak p}$.

**Reduction.** Distinct isotypic subspaces are orthogonal. A vector in the radical on one such subspace is therefore orthogonal to all of $X$ and is zero. If the form does not take both signs on the indicated sum, replacing it by its negative if necessary gives the hypothesis.

## Lean verification

Positivity is a hypothesis in the proof by contradiction. Its formalization imposes no positivity condition on the other compact types.

[`PositiveOnFirstNoncompactLevel`](../../../../../lean/AlgebraicFPP/Symplectic/Form.lean#L29)
