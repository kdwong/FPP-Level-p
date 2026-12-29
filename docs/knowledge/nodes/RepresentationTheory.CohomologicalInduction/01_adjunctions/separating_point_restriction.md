---
id: classical_fpp.separating_point_restriction
title: Rational representations restricted to separating points
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.rational_point_representations
- classical_fpp.rational_compact_multiplicity
source:
  spans:
  - artifact: proof-classicalfpp-separatingpointrestriction
    locator: line 137, ClassicalFPP.RationalComodule.continuous_restriction_orbit
lean:
  repository: fpp
  modules:
  - SharedGK.RationalRepresentations.SeparatingPoints
  - ClassicalFPP.SeparatingPointRestriction
  declarations:
  - ClassicalFPP.RationalComodule.SeparatingPointFamily
  - ClassicalFPP.RationalComodule.colinear_of_separatingPoints
  - ClassicalFPP.RationalComodule.restrictionHomEquiv
  - ClassicalFPP.RationalComodule.restrictionSubrepresentationOrderIso
  - ClassicalFPP.RationalComodule.restriction_irreducible
  - ClassicalFPP.RationalComodule.restriction_isotypic
  - ClassicalFPP.RationalComodule.continuous_restriction_orbit
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational representations restricted to separating points

**Statement.** Let $B$ be a commutative complex Hopf algebra. A family of algebraic points is separating if equality at every point of the family implies equality in $B$. Restriction to a separating group of points preserves and reflects rational intertwining maps, rational subrepresentations, and irreducibility. The full isotypic evaluation image is unchanged. If all coordinate functions on a topological group of points are continuous, every orbit map of a rational representation on a normed complex vector space is continuous.

**Proof plan.**

1. Separation identifies tensors from all their evaluations. Apply this fact to the coaction identities for a linear map and for a subspace.
2. The resulting intertwining equivalence identifies the two evaluation maps on pure tensors. Expand a coaction tensor into a finite sum to prove continuity. $\square$

**Scope.** All assertions retain the action of every component of the group. No connectedness or finite multiplicity assumption is imposed.
