---
id: classical_fpp.spin
title: Compact spinors and Clifford multiplication
kind: proposition
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.compact
- classical_fpp.branching
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 28–34
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Retain the actual inducing-fiber projections and orientations in every matrix element.
---

# Compact spinors and Clifford multiplication

**Statement.** For the compact spin cover use $c(e)c(f)+c(f)c(e)=-2\langle e,f\rangle$ on a Euclidean Clifford module. Determine the compact spin or half-spin summands and the nonzero multiplication and inclusion maps between the summands used on the orthogonal end.

**Proof plan.**

1. Distinguish the two chiralities in even dimension. Compute the compact infinitesimal rotation on spinors and the weight of the inducing fiber. Match the half-integral highest weights to the compact cover and compute the norms in Lemmas 9.1 and 9.4 separately.

**Verification required.** Retain the actual inducing-fiber projections and orientations in every matrix element.

**Direct dependencies.** [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.branching|Finite-dimensional compact tensor and branching rules]].

Proposed declaration · `ClassicalFPP.compactSpinBranching`. The Lean proof is outstanding.
