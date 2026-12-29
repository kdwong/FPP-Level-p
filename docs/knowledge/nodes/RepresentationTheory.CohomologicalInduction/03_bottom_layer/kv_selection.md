---
id: classical_fpp.kv_selection
title: The image of the left bottom layer
kind: theorem
status: proved
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.kv_comparison
source:
  spans:
  - artifact: classical-fpp-70
    locator: §2.2, p. 4, Theorem 2.3
lean:
  repository: fpp
  modules:
  - SharedGK.BottomLayer.LeftBottomLayer
  - SharedGK.BottomLayer.PrescribedPullback
  - SharedGK.BottomLayer.LeftCorrespondence
  declarations:
  - ClassicalFPP.ABPTV.leftBottomLayerMap
  - ClassicalFPP.ABPTV.leftImageInQuotient_eq
  - ClassicalFPP.ABPTV.prescribed_pullback
  - ClassicalFPP.ABPTV.comparesBottomLayers
  - ClassicalFPP.ABPTV.exists_left_image
---

# The image of the left bottom layer

Write $b$ for the compact map and $i:W\hookrightarrow \mathcal L_{\mathfrak q,S}(Z)$, $p:W\twoheadrightarrow X$ for the selected subquotient. Its bottom layer is $p(i^{-1}(\operatorname{im} b))$.

**Proof.** Pull the prescribed subquotient back through the comparison. The commutative square for the compact maps identifies the two inverse images after transport. Taking their images under the quotient maps gives equality of the selected bottom layers. $\square$

## Lean verification

[`leftBottomLayerMap`](../../../../../lean/SharedGK/BottomLayer/LeftBottomLayer.lean#L85) · [`leftImageInQuotient_eq`](../../../../../lean/SharedGK/BottomLayer/LeftBottomLayer.lean#L133) · [`prescribed_pullback`](../../../../../lean/SharedGK/BottomLayer/PrescribedPullback.lean#L30) · [`comparesBottomLayers`](../../../../../lean/SharedGK/BottomLayer/LeftCorrespondence.lean#L36) · [`exists_left_image`](../../../../../lean/SharedGK/BottomLayer/LeftCorrespondence.lean#L45)
