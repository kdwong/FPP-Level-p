---
id: classical_fpp.compact
title: Exact compact multiplicities
kind: proposition
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.pair
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 2–5
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Use the full rational representation of a disconnected group. Equality of the highest weights on its identity
    component alone need not identify its compact types.
---

# Exact compact multiplicities

**Statement.** For each irreducible rational compact type $V_\tau$ let $M_\tau(X)=\operatorname{Hom}_K(V_\tau,X)$. On locally finite rational $K$-modules this functor is exact. Evaluation identifies $M_\tau(X)\otimes V_\tau$ with the full isotypic space $X[\tau]$, and $X$ is the algebraic direct sum of these spaces.

**Proof plan.**

1. Apply complete reducibility to finite-dimensional rational submodules. To lift a map from a finite-dimensional $V_\tau$ across a surjection, lift a basis and take the sum of the finite-dimensional $K$-spans. Split the resulting finite-dimensional surjection over its image. Apply Schur's lemma and evaluation on each finite semisimple submodule.

**Verification required.** Use the full rational representation of a disconnected group. Equality of the highest weights on its identity component alone need not identify its compact types.

**Direct dependencies.** [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]].

Proposed declaration · `ClassicalFPP.compactMultiplicity_exact`. The Lean proof is outstanding.
