---
id: classical_fpp.covering
title: Descent of modules under a finite central covering
kind: lemma
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.pair
- classical_fpp.compact
- classical_fpp.cohom
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 38
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The root inequalities alone do not prove descent of an inducing module.
---

# Descent of modules under a finite central covering

**Statement.** For a finite central covering with kernel $D$, inflation identifies the algebraic module category downstairs with the full subcategory upstairs on which $D$ acts trivially. For a corresponding Levi the same equivalence holds.

**Proof plan.**

1. Descend the compact action and use the identity of Lie algebras to descend the infinitesimal action. The kernel acts trivially on every root space and the nilradical determinant. Decompose by the finite central characters and carry the defining induction functor and its derived functors through the trivial-character summand.

**Verification required.** The root inequalities alone do not prove descent of an inducing module.

**Direct dependencies.** [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]], [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]].

Proposed declaration · `ClassicalFPP.centralKernel_descent`. The Lean proof is outstanding.
