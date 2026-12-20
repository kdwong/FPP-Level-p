---
id: classical_fpp.classical
title: Classical pairs, compact contents and inducing parameters
kind: definition
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.classical_pair_def
- classical_fpp.pair
- classical_fpp.compact
- classical_fpp.roots
- classical_fpp.character
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 2, Theorem 1.1, group, module and infinitesimal character
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: Handle low ranks and accidental isomorphisms by their actual Lie algebras; at the main theorem retain only
    the simple real Lie algebras.
---

# Classical pairs, compact contents and inducing parameters

**Statement.** Specify the matrix pairs for $\mathfrak{sl}$, $\mathfrak{su}$, $\mathfrak{su}^*$, $\mathfrak{sp}$, $\mathfrak{so}$ and $\mathfrak{so}^*$ in their real forms, compact forms and complex forms viewed as real. Include the actual compact lattices for the linear spin covers.

**Proof plan.**

1. Identify $\mathfrak p$ as a compact representation for each pair. Translate the lowest-type and Cartan parameter dictionaries of Salamanca-Riba–Vogan and, in the quaternionic cases, Li–Paul–Tan–Zhu. Compute the projected compact contents, the discrete inducing planes and the signed or absolute infinitesimal coordinates in each family's lemmas.

**Verification required.** The abstract algebraic Cartan pair is checked. Identify the pairs, compact lattices and parameter formulas for the concrete classical groups, including low ranks and accidental isomorphisms.

**Direct dependencies.** [[node:classical_fpp.classical_pair_def|Classical groups and algebraic Cartan pairs]], [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]], [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.roots|The classical root inequalities]], [[node:classical_fpp.character|Real infinitesimal character]].

Proposed declaration · `ClassicalFPP.classicalPairData`. The Lean proof is outstanding.
