---
id: classical_fpp.result_7_4
title: Lemma 7.4 — Plane exchange and the isotropic two-plane end (application to Theorem 1.1)
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_3_6
- classical_fpp.result_3_7
- classical_fpp.result_3_9
- classical_fpp.spin_genuine_norms
- classical_fpp.spin_inducing_circle
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 52, Lemma 7.4
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionSevenExchangeMap
  - ClassicalFPP.SectionSevenComparison
  - ClassicalFPP.SectionSevenLowest
  - ClassicalFPP.SpinCompactTransition
  - ClassicalFPP.SectionSevenExchange
  - ClassicalFPP.SectionSevenEnd
  - ClassicalFPP.SectionSevenBranching
  declarations:
  - ClassicalFPP.SectionSeven.LocalOperator.Exchange.transition
  - ClassicalFPP.SectionSeven.LocalOperator.PlaneEnd.transition
  - ClassicalFPP.SectionSeven.Lowest.inverse
  - ClassicalFPP.SectionSeven.Lowest.regular
  - ClassicalFPP.SpinClifford.evaluationFibreEquiv
  - ClassicalFPP.SectionSeven.exchange_transition
  - ClassicalFPP.SectionSeven.endAction_ne
  - ClassicalFPP.SectionSeven.exchange_weights
  - ClassicalFPP.SectionSeven.end_lowest
---

# 7.4 — Plane exchange and the isotropic two-plane end

**Statement in the manuscript.** For $`L\geq K\geq2`$, the exchange of $`D_L|\det|^x`$ and $`D_K|\det|^y`$ has transition
```math
(L,K)\longrightarrow(L+1,K-1),\qquad u=x-y,\qquad\kappa=(L-K+2)/2.
```
Negating the second coordinates gives the other orientation. The two normalized operators are inverse on the lowest local type for every real $`u`$. For the isotropic two-plane parabolic in $`\mathrm{Spin}_0(2,2b+1)`$, $`2\leq k\leq2b+1`$, the transition $`(k-1/2,S)\to(k+1/2,S)`$ has $`u=x`$ and $`\kappa=k/2`$.

**Proof.** Compute the two compact Casimir differences on the fixed circle weights. The projected coefficient is nonzero in the specified spin summands. Apply [Lemma 3.9](../../../paper/03.md#L112) and [Lemma 3.7](../../../paper/03.md#L90). The normalization on the lowest type and the two orientation calculations are on pp. 52–54. $`\square`$

## Application in Lean

Both transition constants are calculated. Continuation gives inverse identities in the limit. At a wall regularity on the lowest type identifies the limits with the actual values of the operators.

Let $`i:U\to V`$ and $`j:U\to W`$ be embeddings of the lowest type. For opposite normalized families $`A(z):V\to W`$ and $`B(-z):W\to V`$, regular on the indicated copies of $`U`$,
```math
A(z)i=j,\qquad B(-z)j=i,\qquad B(-z)A(z)i=i,\qquad A(z)B(-z)j=j.
```

[Hypotheses for the genuine series](../../../paper/dependence.md#the-three-hypotheses-of-section-7)

**Lean.** [`Exchange.transition`](../../../../../lean/ClassicalFPP/SectionSevenExchangeMap.lean#L86) · [`PlaneEnd.transition`](../../../../../lean/ClassicalFPP/SectionSevenComparison.lean#L105) · [`inverse`](../../../../../lean/ClassicalFPP/SectionSevenLowest.lean#L42) · [`regular`](../../../../../lean/ClassicalFPP/SectionSevenLowest.lean#L36) · [`evaluationFibreEquiv`](../../../../../lean/ClassicalFPP/SpinCompactTransition.lean#L19) · [`exchange_transition`](../../../../../lean/ClassicalFPP/SectionSevenExchange.lean#L109) · [`endAction_ne`](../../../../../lean/ClassicalFPP/SectionSevenEnd.lean#L95) · [`exchange_weights`](../../../../../lean/ClassicalFPP/SectionSevenBranching.lean#L55) · [`end_lowest`](../../../../../lean/ClassicalFPP/SectionSevenBranching.lean#L96)
