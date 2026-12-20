---
id: classical_fpp.branching
title: Finite-dimensional compact tensor and branching rules
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.compact
- classical_fpp.roots
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 3, 7–8, compact tensor rules and the ambient occurrence required in (3.3)
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: For every restriction of a detecting type enumerate all local summands meeting the inducing fiber. A single
    branching occurrence suffices only for an existence assertion.
---

# Finite-dimensional compact tensor and branching rules

**Statement.** Use the compact-group highest-weight classification, the minuscule tensor rule, the classical Pieri and restriction rules and the extremal-weight component theorem for the factors in the manuscript. A signed orthogonal type at middle exterior degree retains its Hodge component.

**Proof plan.**

1. Translate the rules into the actual compact weight lattices. Apply them to exterior or symmetric squares, primitive symplectic powers, harmonic orthogonal columns and their restrictions. For the middle column, verify Hodge complementation and the signed summands. Compare Okada and the tensor criterion of Parthasarathy–Ranga Rao–Varadarajan.

**Verification required.** For every restriction of a detecting type enumerate all local summands meeting the inducing fiber. A single branching occurrence suffices only for an existence assertion.

**Direct dependencies.** [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.roots|The classical root inequalities]].

Proposed declaration · `ClassicalFPP.compactTensorRules`. The Lean proof is outstanding.
