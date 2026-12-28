---
id: classical_fpp.zuckerman_complex
title: Cohomology of the termwise Zuckerman complex
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.algebraic_cohomology_def
- classical_fpp.rational_pair_subquotients
source:
  spans:
  - artifact: proof-classicalfpp-zuckermancomplex
    locator: line 121, ClassicalFPP.ProperThetaStableParabolic.isCohomologicallyInduced_of_resolution
lean:
  repository: fpp
  modules:
  - ClassicalFPP.PairCohomology
  - ClassicalFPP.ZuckermanComplex
  declarations:
  - ClassicalFPP.Representations.Cochain.cohomology
  - ClassicalFPP.Representations.Cochain.isCohomology_cohomology
  - ClassicalFPP.Representations.Cochain.equiv_cohomology_of_isCohomology
  - ClassicalFPP.Representations.Cochain.zuckerman
  - ClassicalFPP.Representations.isDerivedZuckerman_of_resolution
  - ClassicalFPP.ProperThetaStableParabolic.isCohomologicallyInduced_of_resolution
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Cohomology of the termwise Zuckerman complex

**Statement.** A cochain complex of algebraic pair modules has cohomology given by the quotient of the simultaneous kernel of the outgoing differential by the image of the incoming differential, with zero boundaries in degree zero. Every realization for the same complex is isomorphic to that quotient. Right-adjoint Zuckerman objects in each degree determine the differentials of a new complex, and an injective resolution with such termwise objects realizes the right-derived relation by this quotient.

**Proof plan.**

1. Factor the incoming differential through the outgoing kernel and take its rational image. Use simultaneous stability for the induced actions on the quotient. Compare two realizations by their vector-space quotient maps and use their equivariance to preserve both actions.
2. Lift each differential by the right-adjoint property. After composing a consecutive pair with the Zuckerman counit the result is zero, so uniqueness in the adjunction proves that the new differentials compose to zero.

**Scope.** The construction uses an injective resolution and right-adjoint objects in its terms. The [rational right adjoints](../01_adjunctions/rational_right_adjoints.md) supply the termwise objects. [Injective resolutions](../01_adjunctions/algebraic_injective_resolutions.md) are also constructed. [Independence of resolution](zuckerman_resolution_independence.md) follows from comparing them as cochain complexes in the abelian category of pair modules. The result applies before imposing Harish–Chandra finiteness conditions.
