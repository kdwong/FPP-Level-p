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
- classical_fpp.central_descent_core
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 30, Lemma 10.1, inflation and finite central descent
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The root inequalities alone do not prove descent of an inducing module.
---

# Descent of modules under a finite central covering

**Statement.** For a finite central covering with kernel $D$, inflation identifies the algebraic module category downstairs with the full subcategory upstairs on which $D$ acts trivially. For a corresponding Levi the same equivalence holds.

**Proof plan.**

1. Descend the compact action and use the identity of Lie algebras to descend the infinitesimal action. The kernel acts trivially on every root space and the nilradical determinant. Decompose by the finite central characters and carry the defining induction functor and its derived functors through the trivial-character summand.

**Verification required.** Lean proves unique descent of group representations with trivial kernel action, including the correspondence of intertwining maps, invariant subspaces and invariant Hermitian forms. Rational descent and compatibility with the infinitesimal action remain to be proved for the algebraic pairs. The cohomological induction assertion is separate.

**Direct dependencies.** [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]], [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]].

Checked group assertion · `ClassicalFPP.centralKernel_descent`. Its algebraic-pair specialization remains outstanding.

Proposed declaration · `ClassicalFPP.pairCoordinates_centralKernel_descent`.
