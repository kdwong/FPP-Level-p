---
id: classical_fpp.rational_exterior_comodule
title: Rational coactions on exterior powers
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.complementary_exterior_duality
- classical_fpp.compact_invariance_opposite_induction
source:
  spans:
  - artifact: proof-classicalfpp-rationalexteriorpower
    locator: line 137, ClassicalFPP.RationalComodule.wedgeProduct_colinear
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ExteriorComodule
  - ClassicalFPP.RationalExteriorPower
  declarations:
  - ClassicalFPP.RationalComodule.exteriorAlgebraComodule
  - ClassicalFPP.RationalComodule.exteriorPowerComodule
  - ClassicalFPP.RationalComodule.exteriorPower_atPoint
  - ClassicalFPP.RationalComodule.wedgeProduct_colinear
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational coactions on exterior powers

**Statement.** Let $B$ be a commutative bialgebra over $\mathbb C$, and let $\delta:W\to W\otimes B$ be a right coaction. There is a multiplicative coaction on the exterior algebra of $W$ extending $\delta$. Every homogeneous exterior power is stable, and exterior multiplication is colinear. For each $\mathbb C$-algebra homomorphism $p:B\to\mathbb C$, evaluation on the $n$-th exterior power gives $\bigwedge^n((1_W\otimes p)\delta)$.

**Proof plan.**

1. The image of each degree-one generator squares to zero in the exterior algebra tensored with $B$, by anticommutativity and commutativity of $B$. The defining universal property gives the multiplicative extension. Its coassociativity and counit identities hold on generators and hence on the algebra.
2. Multiplication adds exterior degrees, so the extension preserves each homogeneous summand. Multiplicativity of the coaction identifies the tensor-product coaction followed by exterior multiplication with exterior multiplication followed by the coaction. Apply $p$ to the coefficient factor and use equality on exterior generators to obtain the evaluation formula. $\square$

**Scope.** For a compact coordinate bialgebra these are the rational exterior powers entering the relative complexes.
