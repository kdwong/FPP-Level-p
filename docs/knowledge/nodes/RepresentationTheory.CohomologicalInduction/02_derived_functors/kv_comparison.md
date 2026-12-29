---
id: classical_fpp.kv_comparison
title: Compact change of groups and the middle degree
kind: theorem
status: proved
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.kv_normalized
source:
  spans:
  - artifact: classical-fpp-70
    locator: §2.2, p. 4, Theorem 2.3
lean:
  repository: fpp
  modules:
  - SharedGK.DerivedFunctors.CompactBaseChange
  - SharedGK.Comparison.AmbientMiddle
  declarations:
  - Langlands.RealCoveringGroups.HarishChandraPair.CompactMap.changeInduction
  - Langlands.RealCoveringGroups.HarishChandraPair.CompactMap.changeZuckerman
  - Langlands.RealCoveringGroups.HarishChandraPair.CompactMap.changeRightZuckerman
  - ClassicalFPP.ABPTV.hasAmbientComparison
---

# Compact change of groups and the middle degree

The change of groups induces a natural comparison on the right derived functors. For a Cartan pair and the compatible data of the bottom-layer construction, the middle comparison identifies the two ambient compact realizations. Compact evaluation commutes with the comparison. The latter identity is required to identify the images of the compact maps.

## Lean verification

[`changeInduction`](../../../../../lean/SharedGK/DerivedFunctors/CompactBaseChange.lean#L66) · [`changeZuckerman`](../../../../../lean/SharedGK/DerivedFunctors/CompactBaseChange.lean#L74) · [`changeRightZuckerman`](../../../../../lean/SharedGK/DerivedFunctors/CompactBaseChange.lean#L80) · [`hasAmbientComparison`](../../../../../lean/SharedGK/Comparison/AmbientMiddle.lean#L33)
