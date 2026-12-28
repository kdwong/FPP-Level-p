---
id: classical_fpp.kv_normalized
title: Normalization and the derived functors
kind: definition
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.kv_adjoints
- classical_fpp.kv_resolutions
source:
  spans:
  - artifact: classical-fpp-70
    locator: §2.2, p. 4, Theorem 2.3
lean:
  repository: fpp
  modules:
  - SharedGK.Opposed
  - SharedGK.Compact
  - SharedGK.CompactRestriction
  - SharedGK.Derived
  - SharedGK.RightDerived
  declarations:
  - Langlands.RealCoveringGroups.HarishChandraPair.Opposed.normalizedInduction
  - Langlands.RealCoveringGroups.HarishChandraPair.Stable.Projection.normalizedCoinduction
  - Langlands.RealCoveringGroups.HarishChandraPair.CompactMap.leftBernstein
  - Langlands.RealCoveringGroups.HarishChandraPair.CompactMap.rightZuckerman
  - Langlands.RealCoveringGroups.HarishChandraPair.CompactMap.leftCohomologicalInduction
  - Langlands.RealCoveringGroups.HarishChandraPair.CompactMap.rightCohomologicalInduction
---

# Normalization and the derived functors

Fix a compatible compact homomorphism and a stable Levi projection. Twist the inducing object by the determinant of the nilradical and inflate it. For the left functor use the opposed projection, Lie induction and the left derived Bernstein functor. For the right functor use Lie coinduction and the right derived Zuckerman functor. The degree is any nonnegative integer. The left construction includes the opposed-subalgebra data.

## Lean verification

[`normalizedInduction`](../../../../../lean/SharedGK/Opposed.lean#L69) · [`normalizedCoinduction`](../../../../../lean/SharedGK/Opposed.lean#L48) · [`leftBernstein`](../../../../../lean/SharedGK/Compact.lean#L107) · [`rightZuckerman`](../../../../../lean/SharedGK/CompactRestriction.lean#L79) · [`leftCohomologicalInduction`](../../../../../lean/SharedGK/Derived.lean#L24) · [`rightCohomologicalInduction`](../../../../../lean/SharedGK/RightDerived.lean#L23)
