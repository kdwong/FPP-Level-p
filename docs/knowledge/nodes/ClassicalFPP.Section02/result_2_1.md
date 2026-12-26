---
id: classical_fpp.result_2_1
title: Definition 2.1 — Lowest types and the first noncompact level
kind: definition
status: formalized
primary_topic: ClassicalFPP.Section02
topics:
- ClassicalFPP.Section02
uses:
- classical_fpp.compact
- classical_fpp.rational_level_def
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 3, Definition 2.1
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The definition applies to any algebraic Cartan pair with a chosen compact positive root system,
    invariant weight norm, and adjoint $K$-action on $\mathfrak p$. In each classical family one must identify
    these data with those used for its explicit weights.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalFirstLevel
  declarations:
  - ClassicalFPP.HarishChandraAction.firstNoncompactLevel
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Lowest types and the first noncompact level

**Statement.** Let $X$ be an irreducible Harish-Chandra module for $(\mathfrak g,K)$, write $\mathfrak g=\mathfrak k\oplus\mathfrak p$, and let $\rho_c$ be the half-sum of the chosen positive compact roots. For a compact type $V_\tau$ let $X[\tau]$ be its full isotypic subspace. The lowest types and the first noncompact level are $$\mathcal L(X)=\underset{X[\mu]\ne0}{\arg\min}\,\|\mu+2\rho_c\|^2,\qquad X_{\leq\mathfrak p}=\sum_{\mu\in\mathcal L(X)}\left(X[\mu]+\sum_{V_\tau\subset V_\mu\otimes\mathfrak p}X[\tau]\right).$$ The invariant form is indefinite up to level $\mathfrak p$ if it takes both signs on this subspace.

**Construction.**

1. For each compact type, $$X[\tau]=\sum_{f\in\operatorname{Hom}_K(V_\tau,X)}\operatorname{im}f.$$ An absent type contributes zero.

**Scope.** The definition applies to any algebraic Cartan pair with a chosen compact positive root system, invariant weight norm, and adjoint $K$-action on $\mathfrak p$. In each classical family one must identify these data with those used for its explicit weights.

**Existing declarations.** `ClassicalFPP.CompactType.isotypic_eq_bot_of_absent`.

**Direct dependencies.** [[node:classical_fpp.compact|Exact compact multiplicities]], [[node:classical_fpp.rational_level_def|The rational first noncompact level]].

[Paper, p. 3](../../../../paper/FPP_Classical_Revised.pdf#page=3) · [TeX source, line 124](../../../../paper/FPP_Classical_Revised.tex#L124).
