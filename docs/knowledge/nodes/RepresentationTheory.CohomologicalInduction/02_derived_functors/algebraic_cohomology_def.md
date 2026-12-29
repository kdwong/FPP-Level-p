---
id: classical_fpp.algebraic_cohomology_def
title: Algebraic coinduction and the derived Zuckerman relation
kind: definition
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.hc_module_def
source:
  spans:
  - artifact: proof-classicalfpp-algebraiccohomology
    locator: line 98, ClassicalFPP.Representations.IsDerivedZuckerman
lean:
  repository: fpp
  modules:
  - SharedGK.Modules.Basic
  - ClassicalFPP.AlgebraicCohomology
  - SharedGK.Resolutions.Injectives
  - SharedGK.DerivedFunctors.RightDerived
  declarations:
  - ClassicalFPP.Representations
  - ClassicalFPP.Representations.InjectiveResolution
  - ClassicalFPP.Representations.Cochain.IsCohomology
  - ClassicalFPP.Representations.IsCoinduced
  - ClassicalFPP.Representations.IsZuckerman
  - ClassicalFPP.Representations.IsDerivedZuckerman
  - Langlands.HarishChandra.GK.injectiveResolution
  - Langlands.RealCoveringGroups.HarishChandraPair.CompactMap.rightCohomologicalInduction
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Algebraic coinduction and the derived Zuckerman relation

**Definition.** For the algebraic pair $H=(\mathfrak g,K)$, the ambient category is `Langlands.HarishChandra.GK H`. A coordinate description consists of the underlying space, the Lie action, the coaction of $\mathbb C[K]$ and the compatibility of the two actions. The cohomology in degree $j$ is $\ker d^j/\operatorname{im}d^{j-1}$, with zero boundaries in degree zero. Both actions descend to this quotient.

**Statement.** Define parabolic coinduction and the Zuckerman functor by their right adjunctions on algebraic pair modules. Define the relation giving the derived value in degree $j$ by applying the Zuckerman adjunction termwise to an injective resolution and taking cycles modulo boundaries.

**Proof plan.**

1. Take the resolution in the category of all algebraic pair modules. Require the maps of complexes and the identification of the cohomology module to commute with both actions.

**Scope.** The checked declarations define the relations on algebraic pair modules. The [right adjoints](../01_adjunctions/rational_right_adjoints.md), [injective resolutions](../01_adjunctions/algebraic_injective_resolutions.md) and [comparison of choices](zuckerman_resolution_independence.md) establish existence and independence up to isomorphism in this category.
