---
id: classical_fpp.result_7_5
title: Lemma 7.5 — Orientation parity (application to Theorem 1.1)
kind: lemma
status: proved
primary_topic: RepresentationTheory.ClassicalFPP
topics:
- RepresentationTheory.ClassicalFPP
uses:
- classical_fpp.result_7_4
- classical_fpp.gltransfer
source:
  spans:
  - artifact: classical-fpp-70
    locator: p. 54, Lemma 7.5
lean:
  repository: fpp
  modules:
  - AlgebraicFPP.PlaneTemperedOrientation
  - AlgebraicFPP.SelectedPlaneOrientation
  - AlgebraicFPP.PlaneParityIntegral
  - ClassicalFPP.SectionSevenAlgebraicOrientation
  - AlgebraicFPP.ClassicalSignatureTransfer
  - AlgebraicFPP.OrthogonalDescent
  - AlgebraicFPP.PlaneExchangeOrientation
  - AlgebraicFPP.PrincipalDescent
  declarations:
  - ClassicalFPP.SectionSeven.PlaneCartan.lemma75_induced
  - ClassicalFPP.SectionSeven.PlaneCartan.lemma75_product
  - ClassicalFPP.SectionSeven.lemma75_selected
  - ClassicalFPP.SectionSeven.Orientation.preserves_plane_exchange
  - ClassicalFPP.SectionSeven.lemma75
  - ClassicalFPP.ABPTV.descent_of_genuine_data
  - ClassicalFPP.SectionSix.theorem11_signature_by_descent
  - ClassicalFPP.SectionSeven.Orientation.exchange_parts
  - ClassicalFPP.SectionSix.orthogonal_descent_of_integral
---

# 7.5 — Orientation parity

**Statement in the manuscript.** For $`l_i\geq2`$ the tempered induction of $`\boxtimes_{i=1}^aD_{l_i}`$ from the real two-plane factors to $`\mathrm{GL}(2a,\mathbb R)`$ restricts to the positive-determinant subgroup as two inequivalent irreducibles. The parity of the number of negative plane orientations distinguishes the summands. Plane permutations preserve this parity. The assertions also hold for products with positive determinant product and for the corresponding spin Levi with fixed residual spin representation.

**Proof.** Use irreducibility before restriction and the two orientation classes for the index-two subgroup. Interchanging two planes has determinant one. The passage to products and to the spin Levi is given on pp. 54–55. $`\square`$

## Application in Lean

The selected multiplicity-one type determines a simple summand. The two parts on the positive component are inequivalent and are indexed by orientation parity. Exchange preserves them at each regular specialization. The plane induction hypothesis supplies the series and the associated comparisons.

For a list of plane signs $`s=(s_1,\ldots,s_a)`$ and a permutation $`\pi`$ of the planes, the orientation character satisfies
```math
\prod_{i=1}^a s_{\pi(i)}=\prod_{i=1}^a s_i.
```

If $`T`$ and $`T'`$ denote the orientation involutions, the normalized comparison $`A(z)`$ at a regular value satisfies
```math
A(z)\ker(T-\epsilon)\subseteq\ker(T'-\epsilon),\qquad \epsilon\in\{-1,1\}.
```

[Hypotheses for the genuine series](../../../paper/dependence.md#the-three-hypotheses-of-section-7)

**Lean.** [`lemma75_induced`](../../../../../lean/AlgebraicFPP/PlaneTemperedOrientation.lean#L81) · [`lemma75_product`](../../../../../lean/AlgebraicFPP/PlaneTemperedOrientation.lean#L52) · [`lemma75_selected`](../../../../../lean/AlgebraicFPP/SelectedPlaneOrientation.lean#L27) · [`preserves_plane_exchange`](../../../../../lean/AlgebraicFPP/PlaneParityIntegral.lean#L77) · [`lemma75`](../../../../../lean/ClassicalFPP/SectionSevenAlgebraicOrientation.lean#L72) · [`descent_of_genuine_data`](../../../../../lean/AlgebraicFPP/ClassicalSignatureTransfer.lean#L32) · [`theorem11_signature_by_descent`](../../../../../lean/AlgebraicFPP/OrthogonalDescent.lean#L131) · [`exchange_parts`](../../../../../lean/AlgebraicFPP/PlaneExchangeOrientation.lean#L51) · [`orthogonal_descent_of_integral`](../../../../../lean/AlgebraicFPP/PrincipalDescent.lean#L45)
