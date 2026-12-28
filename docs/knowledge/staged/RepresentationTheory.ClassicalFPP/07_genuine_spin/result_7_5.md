---
id: classical_fpp.result_7_5
title: Lemma 7.5 — Orientation parity
kind: lemma
status: staged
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
  - ClassicalFPP.SectionSevenAlgebraicOrientation
  declarations:
  - ClassicalFPP.SectionSeven.lemma75
---

# 7.5 — Orientation parity

**Statement.** For $l_i\geq2$ the tempered induction of $\boxtimes_{i=1}^aD_{l_i}$ from the real two-plane factors to $\mathrm{GL}(2a,\mathbb R)$ restricts to the positive-determinant subgroup as two inequivalent irreducibles. The parity of the number of negative plane orientations distinguishes the summands. Plane permutations preserve this parity. The assertions also hold for products with positive determinant product and for the corresponding spin Levi with fixed residual spin representation.

**Proof.** Use irreducibility before restriction and the two orientation classes for the index-two subgroup. Interchanging two planes has determinant one. The passage to products and to the spin Levi is given on pp. 54–55. $\square$

## Lean verification

The assertion includes the two distinct summands on restriction and preservation of the selected summand under interchange.

[`lemma75`](../../../../../lean/ClassicalFPP/SectionSevenAlgebraicOrientation.lean#L72)
