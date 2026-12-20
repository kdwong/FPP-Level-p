---
id: classical_fpp.cohom
title: Normalized cohomological induction and weakly good realizations
kind: definition
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.weakly_good_def
- classical_fpp.parabolic_determinant_normalization
- classical_fpp.zuckerman_complex
- classical_fpp.rational_right_adjoints
- classical_fpp.algebraic_injective_resolutions
- classical_fpp.zuckerman_resolution_independence
- classical_fpp.pair
- classical_fpp.compact
- classical_fpp.roots
- classical_fpp.character
- classical_fpp.weak_range_core
source:
  spans:
  - artifact: classical-fpp-revised
    locator: pp. 2–4, Theorem 1.1 and the range inequalities following Theorem 2.3
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The quantifier in the exclusion ranges over actual realizations. A comparison of root pairings or occurrence
    as a subquotient alone does not give the required isomorphism.
---

# Normalized cohomological induction and weakly good realizations

**Statement.** For a $\theta$-stable parabolic $\mathfrak q=\mathfrak l+\mathfrak u$, put $S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$. A proper weakly good realization of $X$ consists of $\mathfrak q\ne\mathfrak g$, an irreducible Levi module $Z$ of infinitesimal character $\lambda_Z$, and an isomorphism $X\simeq R^S_{\mathfrak q}(Z)$ such that $\operatorname{Re}\langle\lambda_Z+\rho(\mathfrak u),\beta^\vee\rangle\ge0$ for every root $\beta$ in $\mathfrak u$. Here $\rho(\mathfrak u)$ is the half-sum of those roots. Strict positivity for every such root is the good-range condition.

**Proof plan.**

1. Normalized cohomological induction exists and is independent of the choices of normalized inflation, parabolic coinduction, injective resolution, and termwise Zuckerman objects. Verify the parameter shift $\rho(\mathfrak u)$ and lowest compact shift $2\rho(\mathfrak u\cap\mathfrak p)$. Supply induction in stages, good-range nonvanishing and irreducibility, and the irreducible-or-zero theorem for weakly good induction of an irreducible Levi datum, in the conventions of Knapp–Vogan, [Theorem 0.50](https://www.math.stonybrook.edu/~aknapp/books/kv.html).
2. Apply the checked implication from good to weakly good range. At a wall prove separately that the induced module is nonzero and isomorphic to the specified $X$.

**Verification required.** The differential of the determinant character, its agreement with the trace on the nilradical, and the realization relations are checked. The algebraic right adjoints are constructed. An injective resolution and cohomology module exist in every degree. The [comparison theorem](../../nodes/ClassicalFPP.Foundations/zuckerman_resolution_independence.md) proves uniqueness up to isomorphism. The range theorems remain to be established.

**Direct dependencies.** [[node:classical_fpp.weakly_good_def|The proper weakly good realization predicate]], [[node:classical_fpp.parabolic_determinant_normalization|Determinant normalization on the parabolic and its Levi]], [[node:classical_fpp.zuckerman_complex|Cohomology of the termwise Zuckerman complex]], [[node:classical_fpp.rational_right_adjoints|Rational parabolic and Zuckerman right adjoints]], [[node:classical_fpp.algebraic_injective_resolutions|Injective resolutions and algebraic cohomological induction]], [[node:classical_fpp.zuckerman_resolution_independence|Independence of choices in algebraic cohomological induction]], [[node:classical_fpp.pair|Algebraic Harish–Chandra modules]], [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.roots|The classical root inequalities]], [[node:classical_fpp.character|Real infinitesimal character]], [[node:classical_fpp.weak_range_core|Passage from good range to weakly good range]].

Checked declarations · `ClassicalFPP.ProperThetaStableParabolic.exists_isCohomologicallyInduced` and `ClassicalFPP.ProperThetaStableParabolic.equiv_of_isCohomologicallyInduced`.

Proposed declaration · `ClassicalFPP.weaklyGoodCohomologicalInduction_range`. The range theorems remain open.
