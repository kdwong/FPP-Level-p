---
id: classical_fpp.level
title: All lowest types and their first noncompact level
kind: definition
status: staged
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.rational_level_def
- classical_fpp.compact
- classical_fpp.forms
- classical_fpp.roots
- classical_fpp.first_level_core
- classical_fpp.lowest_type_existence
- classical_fpp.rational_highest_weights
- classical_fpp.lowest_weight_lattice
- classical_fpp.orthogonal_hermitian_restriction
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 3, Definition 2.1, the sum of full lowest and first-level isotypic spaces
generality:
  reviewed: true
  prompt: Which hypotheses and representations enter this assertion?
  verdict: The definition uses every minimizing type, including ties, and the full isotypic space in the selected
    irreducible module.
---

# All lowest types and their first noncompact level

**Statement.** Let $L(X)$ be the set of occurring compact types minimizing $\|\mu+2\rho_c\|^2$, where $\rho_c$ is half the sum of the positive compact roots. Set $X_{\leq\mathfrak p}=\sum_{\mu\in L(X)}(X[\mu]+\sum_{\operatorname{Hom}_K(V_\tau,V_\mu\otimes\mathfrak p)\ne0}X[\tau])$. An absent $V_\tau$ contributes zero.

**Proof plan.**

1. Identify compact type labels, including any component character. Prove existence of a minimizer using discreteness of the weight lattice and finiteness in a bounded ball. Use the checked rational supremum of isotypic submodules. Orthogonality and nondegeneracy show that failure of indefiniteness allows a single real rescaling to make the restricted form positive definite.

**Verification required.** The rational tested subspace, including all ties and full isotypic spaces, is checked. Every nonzero rational representation has an occurring compact type, and every compact type has a highest weight. Lean now proves bounded finiteness for every integral basis lattice and every symmetric positive definite weight form, and hence lowest-type existence when the occurring highest weights lie in that lattice. Under explicit compact-point hypotheses, the full tested space is nondegenerate and admits one positive real rescaling when opposite signs are absent. Verify the weight-lattice inclusion and compact-point hypotheses for the concrete groups.

**Direct dependencies.** [[node:classical_fpp.rational_level_def|The rational first noncompact level]], [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.forms|Invariant Hermitian forms and their restrictions]], [[node:classical_fpp.roots|The classical root inequalities]], [[node:classical_fpp.first_level_core|Opposite signs on two full isotypic spaces]].

Checked criterion · `ClassicalFPP.exists_lowest_compact_type`. Its specialization to the concrete compact weight data remains outstanding.

Checked criterion · `ClassicalFPP.exists_lowest_rational_compact_type_of_lattice`. The lattice inclusion remains to be proved for the concrete compact highest weights.

Proposed declaration · `ClassicalFPP.exists_lowest_classical_compact_type`.
