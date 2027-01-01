---
id: classical_fpp.result_2_1
title: Definition 2.1 — Lowest types and the first noncompact level
kind: definition
status: formalized
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.compact
- classical_fpp.rational_level_def
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 3, Definition 2.1
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.HCFirstLevel
  declarations:
  - ClassicalFPP.ABPTV.firstLevel
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# 2.1 — Lowest types and the first noncompact level

Let $\mathcal L(X)$ consist of the occurring highest weights $\mu$ for which $\|\mu+2\rho_c\|$ is minimal. Put
```math
X_{\leq\mathfrak p}=\sum_{\mu\in\mathcal L(X)}
\left(X[\mu]+\sum_{V_\tau\subset V_\mu\otimes\mathfrak p}X[\tau]\right).
```
We say that $X$ is non-unitary up to level $\mathfrak p$ if the invariant form is indefinite on this sum. An absent type contributes zero. All copies of an occurring type contribute.

## Lean verification

The definition uses the full isotypic subspaces, the compact positive system, the invariant norm and the adjoint action on the noncompact summand.

[`firstLevel`](../../../../../lean/AlgebraicFPP/HCFirstLevel.lean#L58)
