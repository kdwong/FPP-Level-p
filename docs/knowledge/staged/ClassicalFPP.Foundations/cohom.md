---
id: classical_fpp.cohom
title: Normalized cohomological induction and the good range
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
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 2–3, 38
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: An occurrence as a subquotient outside the good range cannot discharge the isomorphism required by this
    definition.
---

# Normalized cohomological induction and the good range

**Statement.** For a $\theta$-stable parabolic $\mathfrak q=\mathfrak l+\mathfrak u$, put $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$. A proper good-range realization of $X$ is an isomorphism $X\simeq R^S_{\mathfrak q}(Z)$ from an irreducible Levi module $Z$, with $\mathfrak q\ne\mathfrak g$ and $\operatorname{Re}\langle\lambda_Z+\rho(\mathfrak u),\beta^\vee\rangle>0$ for every root $\beta$ in $\mathfrak u$. The weakly good condition uses $\ge0$.

**Proof plan.**

1. Construct normalized cohomological induction by derived functors on algebraic pairs. Determine the twist and opposite parabolic from the parameter shift $\rho(\mathfrak u)$ and lowest compact shift $2\rho(\mathfrak u\cap\mathfrak p)$. Supply induction in stages and nonzero good-range irreducibility in the convention of Knapp–Vogan, [Theorem 0.50](https://www.math.stonybrook.edu/~aknapp/books/kv.html).

**Verification required.** An occurrence as a subquotient outside the good range cannot discharge the isomorphism required by this definition.

**Direct dependencies.** [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]], [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.roots|The classical root inequalities]], [[node:classical_fpp.character|Real infinitesimal character]].

Proposed declaration · `ClassicalFPP.HasProperGoodRangeRealization`. The Lean proof is outstanding.
