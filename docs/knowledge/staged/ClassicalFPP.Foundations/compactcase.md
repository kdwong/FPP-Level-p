---
id: classical_fpp.compactcase
title: The compact classical case
kind: theorem
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.cohom
- classical_fpp.roots
- classical_fpp.classical
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 30, proof of Theorem 1.1 for compact groups and connected linear forms
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The same Borel realization is weakly good, so every irreducible compact module of positive semisimple rank
    violates the exclusion in Theorem 1.1.
---

# The compact classical case

**Statement.** Let $G$ be compact and connected of positive semisimple rank, and let $V_\mu$ be irreducible of dominant highest weight $\mu$. For a Borel $\mathfrak b=\mathfrak t\oplus\mathfrak u$ defining the positive roots, put $\rho=\frac12\sum_{\alpha>0}\alpha$. The Cartan character of weight $\mu$ gives the proper good-range realization
$$
V_\mu\simeq\mathcal R_{\mathfrak b}^{\dim_{\mathbb C}\mathfrak u}(\mathbb C_\mu),\qquad
\langle\mu+\rho,\alpha^\vee\rangle>0\quad(\alpha>0).
$$

**Proof plan.**

1. Realize the module by compact Borel–Weil in the chosen normalized derived-functor convention. The shifted parameter is $\mu+\rho$, which pairs strictly positively with every positive coroot. Verify the inducing character in the weight lattice of the chosen group.

**Verification required.** The same Borel realization is weakly good, so every irreducible compact module of positive semisimple rank violates the exclusion in [[node:classical_fpp.result_1_1|Theorem 1.1]].

**Direct dependencies.** [[node:classical_fpp.cohom|Normalized cohomological induction and weakly good realizations]], [[node:classical_fpp.roots|The classical root inequalities]], [[node:classical_fpp.classical|Classical pairs, compact contents and inducing parameters]].

Proposed declaration · `ClassicalFPP.compact_hasProperGoodRange`. The Lean proof is outstanding.
