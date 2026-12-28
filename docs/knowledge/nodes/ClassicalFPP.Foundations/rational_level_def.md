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
  - AlgebraicFPP.HCFirstLevel
  declarations:
  - ClassicalFPP.CompactType
  - ClassicalFPP.CompactWeightData
  - ClassicalFPP.CompactType.isotypic_eq_bot_of_absent
  - ClassicalFPP.ABPTV.isotypic_le_firstLevel
  - ClassicalFPP.ABPTV.firstLevel
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# The rational first noncompact level

**Statement.** Let $X$ be a Harish–Chandra module for $(\mathfrak g,K)$. On restriction to $K$, let $X[\tau]$ be the full isotypic subspace of the irreducible compact type $V_\tau$. For the chosen compact weight data, with $\rho_c$ the half-sum of the positive compact roots and $\mathfrak p$ the noncompact summand, put
$$
\mathcal L(X)=\underset{X[\mu]\ne0}{\arg\min}\,\|\mu+2\rho_c\|^2,\qquad
X_{\le\mathfrak p}=\sum_{\mu\in\mathcal L(X)}
\left(X[\mu]+\sum_{V_\tau\subset V_\mu\otimes\mathfrak p}X[\tau]\right).
$$

**Proof.** For each irreducible compact type $V_\tau$, the isotypic subspace $X[\tau]$ is the sum of the images of all $K$-equivariant maps $V_\tau\to X$. The equivalence of rational representations and comodules identifies these maps and preserves their underlying linear maps. Thus the two descriptions give the same subspace. Each summand displayed above is contained in $X_{\le\mathfrak p}$ by the defining property of a sum of subspaces. If a type is absent, every such map is zero, so its summand is zero. $\square$

**Scope.** The compact weight data are fixed. The definition does not require the existence of a minimizing type.
