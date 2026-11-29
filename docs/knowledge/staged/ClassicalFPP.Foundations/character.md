---
id: classical_fpp.character
title: Real infinitesimal character
kind: definition
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.pair
- classical_fpp.roots
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 2–3
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Treat the full pair of central parameters for a complex group regarded as a real group.
---

# Real infinitesimal character

**Statement.** For a Cartan subalgebra $\mathfrak h$ and full Weyl group $W$, let $\chi_\Lambda:Z(U(\mathfrak g))\to\mathbb C$ be evaluation at $W\Lambda$ under the shifted Harish–Chandra isomorphism. Require every central element $z$ to act on $X$ by $\chi_\Lambda(z)$. A real infinitesimal character has a representative in the real span of the weights, allowing the prescribed real central coordinates in a Levi.

**Proof plan.**

1. Specialize the ABPTV central scalar-action predicate to $\chi_\Lambda$. Prove Weyl invariance of evaluation, uniqueness of the dominant representative and the parameter shifts used under induction.

**Verification required.** Treat the full pair of central parameters for a complex group regarded as a real group.

**Direct dependencies.** [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]], [[node:classical_fpp.roots|The classical root inequalities]].

Proposed declaration · `ClassicalFPP.HasDominantRealCharacter`. The Lean proof is outstanding.
