---
id: classical_fpp.algebraic_cohomology_def
title: Algebraic coinduction and the derived Zuckerman relation
kind: definition
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.hc_module_def
source:
  spans:
  - artifact: proof-classicalfpp-algebraiccohomology
    locator: line 124, ClassicalFPP.PairModule.IsDerivedZuckerman
lean:
  repository: fpp
  modules:
  - ClassicalFPP.AlgebraicCohomology
  declarations:
  - ClassicalFPP.PairModule
  - ClassicalFPP.PairModule.InjectiveResolution
  - ClassicalFPP.PairModule.Cochain.IsCohomology
  - ClassicalFPP.PairModule.IsCoinduced
  - ClassicalFPP.PairModule.IsZuckerman
  - ClassicalFPP.PairModule.IsDerivedZuckerman
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Algebraic coinduction and the derived Zuckerman relation

**Statement.** Define parabolic coinduction and the Zuckerman functor by their right adjunctions on algebraic pair modules. Define the relation giving the derived value in degree $j$ by applying the Zuckerman adjunction termwise to an injective resolution and taking cycles modulo boundaries.

**Proof plan.**

1. Take the resolution in the category of all algebraic pair modules. Require the maps of complexes and the identification of the cohomology module to commute with both actions.

**Scope.** The checked declarations define the relations on algebraic pair modules. The [right adjoints](rational_right_adjoints.md), [injective resolutions](algebraic_injective_resolutions.md) and [comparison of choices](zuckerman_resolution_independence.md) establish existence and independence up to isomorphism in this category.
