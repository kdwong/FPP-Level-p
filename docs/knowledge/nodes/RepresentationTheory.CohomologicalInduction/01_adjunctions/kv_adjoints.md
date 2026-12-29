---
id: classical_fpp.kv_adjoints
title: The four adjunctions
kind: theorem
status: proved
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.kv_pair
source:
  spans:
  - artifact: classical-fpp-70
    locator: §2.2, p. 4, Theorem 2.3
lean:
  repository: fpp
  modules:
  - SharedGK.LieInduction.Lie
  - SharedGK.LieInduction.Stable
  - SharedGK.CompactFunctors.CompactRestriction
  - SharedGK.CompactFunctors.BernsteinAdjunction
  declarations:
  - Langlands.RealCoveringGroups.HarishChandraPair.Stable.inductionAdjunction
  - Langlands.RealCoveringGroups.HarishChandraPair.Stable.coinductionAdjunction
  - Langlands.RealCoveringGroups.HarishChandraPair.CompactMap.zuckermanAdjunction
  - Langlands.RealCoveringGroups.HarishChandraPair.CompactMap.bernsteinAdjunction
---

# The four adjunctions

For a stable Lie subalgebra the left adjoint to restriction is induction by the enveloping algebra. The right adjoint is rational coinduction. For compatible compact groups the right adjoint to ordinary restriction is Zuckerman’s functor. Bernstein’s functor is left adjoint to completed restriction.

**Proof.** Evaluation at the unit gives the two Lie adjunctions. For the compact right adjoint, impose the intertwining relations on rational coefficients. For the left adjoint, the Hecke tensor product is balanced over the smaller Hecke algebra. Currying a balanced map gives a morphism with values in the locally unital part of the corresponding Hom space. Evaluation is inverse to this construction. $\square$

## Lean verification

[`inductionAdjunction`](../../../../../lean/SharedGK/LieInduction/Lie.lean#L205) · [`coinductionAdjunction`](../../../../../lean/SharedGK/LieInduction/Stable.lean#L90) · [`zuckermanAdjunction`](../../../../../lean/SharedGK/CompactFunctors/CompactRestriction.lean#L73) · [`bernsteinAdjunction`](../../../../../lean/SharedGK/CompactFunctors/BernsteinAdjunction.lean#L102)
