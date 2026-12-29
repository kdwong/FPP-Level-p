---
id: classical_fpp.kv_identity
title: An unchanged compact group and the full parabolic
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
  - SharedGK.FullParabolic.FixedCompactGroup
  - SharedGK.FullParabolic.FullParabolic
  - SharedGK.FullParabolic.FullLeft
  declarations:
  - Langlands.RealCoveringGroups.HarishChandraPair.FullParabolic.rightInduction_succ
  - Langlands.RealCoveringGroups.HarishChandraPair.FullParabolic.leftInduction_succ
  - Langlands.RealCoveringGroups.HarishChandraPair.FullParabolic.inductionIso
  - Langlands.RealCoveringGroups.HarishChandraPair.FullParabolic.leftInductionIso
---

# An unchanged compact group and the full parabolic

For the identity compact map the positive degrees of both normalized functors vanish. For the full parabolic the degree-zero functors identify with the identity.

**Proof.** With fixed compact group the relevant ordinary functors are exact. Their higher derived functors vanish on resolutions. When the parabolic is full the determinant is trivial, and the unit and counit for the full Lie subalgebra identify the remaining ordinary functors with the identity. $\square$

## Lean verification

[`rightInduction_succ`](../../../../../lean/SharedGK/FullParabolic/FixedCompactGroup.lean#L59) · [`leftInduction_succ`](../../../../../lean/SharedGK/FullParabolic/FixedCompactGroup.lean#L63) · [`inductionIso`](../../../../../lean/SharedGK/FullParabolic/FullParabolic.lean#L105) · [`leftInductionIso`](../../../../../lean/SharedGK/FullParabolic/FullLeft.lean#L36)
