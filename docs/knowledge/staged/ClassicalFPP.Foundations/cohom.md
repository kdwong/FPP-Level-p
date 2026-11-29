---
id: classical_fpp.cohom
title: Normalized cohomological induction and weakly good realizations
kind: definition
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.pair
- classical_fpp.compact
- classical_fpp.roots
- classical_fpp.character
- classical_fpp.weak_range_core
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 2–3, 38
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The quantifier in the exclusion ranges over actual realizations. A comparison of root pairings or occurrence
    as a subquotient alone does not give the required isomorphism.
---

# Normalized cohomological induction and weakly good realizations

**Statement.** For a $\theta$-stable parabolic $\mathfrak q=\mathfrak l+\mathfrak u$, put $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$. A proper weakly good realization of $X$ consists of $\mathfrak q\ne\mathfrak g$, an irreducible Levi module $Z$ of infinitesimal character $\lambda_Z$, and an isomorphism $X\simeq R^S_{\mathfrak q}(Z)$ such that $\operatorname{Re}\langle\lambda_Z+\rho(\mathfrak u),\beta^\vee\rangle\ge0$ for every root $\beta$ in $\mathfrak u$. Here $\rho(\mathfrak u)$ is the half-sum of those roots. Strict positivity for every such root is the good-range condition.

**Proof plan.**

1. Construct normalized cohomological induction by derived functors on algebraic pairs. Determine the twist and opposite parabolic from the parameter shift $\rho(\mathfrak u)$ and lowest compact shift $2\rho(\mathfrak u\cap\mathfrak p)$. Supply induction in stages, good-range nonvanishing and irreducibility, and the irreducible-or-zero theorem for weakly good induction of an irreducible Levi datum, in the conventions of Knapp–Vogan, [Theorem 0.50](https://www.math.stonybrook.edu/~aknapp/books/kv.html).
2. For a given isomorphism in the good range replace each strict inequality by its non-strict consequence. At a wall prove separately that the induced module is nonzero and isomorphic to the specified $X$.

**Verification required.** The quantifier in the exclusion ranges over actual realizations. A comparison of root pairings or occurrence as a subquotient alone does not give the required isomorphism.

**Direct dependencies.** [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]], [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.roots|The classical root inequalities]], [[node:classical_fpp.character|Real infinitesimal character]], [[node:classical_fpp.weak_range_core|Passage from good range to weakly good range]].

Proposed declaration · `ClassicalFPP.HasProperWeaklyGoodRangeRealization`. The Lean proof is outstanding.
