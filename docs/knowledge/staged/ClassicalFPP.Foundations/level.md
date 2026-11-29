---
id: classical_fpp.level
title: All lowest types and their first noncompact level
kind: definition
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.compact
- classical_fpp.forms
- classical_fpp.roots
- classical_fpp.first_level_core
source:
  spans:
  - artifact: classical-fpp-2026
    locator: pp. 2
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The definition uses every minimizing type, including ties, and the full isotypic space in the selected
    irreducible module.
---

# All lowest types and their first noncompact level

**Statement.** Let $L(X)$ be the set of occurring compact types minimizing $\|\mu+2\rho_c\|^2$, where $\rho_c$ is half the sum of the positive compact roots. Set $X_{\leq\mathfrak p}=\sum_{\mu\in L(X)}(X[\mu]+\sum_{\operatorname{Hom}_K(V_\tau,V_\mu\otimes\mathfrak p)\ne0}X[\tau])$. An absent $V_\tau$ contributes zero.

**Proof plan.**

1. Identify compact type labels, including any component character. Prove existence of a minimizer using discreteness of the weight lattice and finiteness in a bounded ball. Specialize the checked supremum of isotypic submodules. Orthogonality and nondegeneracy show that failure of indefiniteness allows a single real rescaling to make the restricted form positive definite.

**Verification required.** The definition uses every minimizing type, including ties, and the full isotypic space in the selected irreducible module.

**Direct dependencies.** [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.forms|Invariant Hermitian forms and their restrictions]], [[node:classical_fpp.roots|The classical root inequalities]], [[node:classical_fpp.first_level_core|Opposite signs on two full isotypic spaces]].

Proposed declaration · `ClassicalFPP.firstNoncompactLevel`. The Lean proof is outstanding.
