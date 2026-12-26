---
id: classical_fpp.rational_level_def
title: The rational first noncompact level
kind: definition
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.hc_module_def
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 3, Definition 2.1, the sum of full lowest and first-level isotypic spaces
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalFirstLevel
  declarations:
  - ClassicalFPP.CompactType
  - ClassicalFPP.CompactWeightData
  - ClassicalFPP.CompactType.isotypic_eq_bot_of_absent
  - ClassicalFPP.HarishChandraAction.isotypic_le_firstNoncompactLevel
  - ClassicalFPP.HarishChandraAction.firstNoncompactLevel
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# The rational first noncompact level

**Statement.** For a rational compact module $X$, let $X[\tau]$ be the full isotypic subspace of the irreducible compact type $V_\tau$. For the chosen compact weight data, with $\rho_c$ the half-sum of the positive compact roots and $\mathfrak p$ the noncompact summand, put
$$
\mathcal L(X)=\underset{X[\mu]\ne0}{\arg\min}\,\|\mu+2\rho_c\|^2,\qquad
X_{\le\mathfrak p}=\sum_{\mu\in\mathcal L(X)}
\left(X[\mu]+\sum_{V_\tau\subset V_\mu\otimes\mathfrak p}X[\tau]\right).
$$

**Proof plan.**

1. Use the sum of the images of all rational intertwiners for each isotypic space. Take the supremum over all minimizing types and their neighbors. An absent type contributes zero.

**Scope.** Lean checks the tested subspace and proves containment of each selected isotypic space. The compact weight data are supplied. Existence of a minimizer and the signature arguments remain separate.
