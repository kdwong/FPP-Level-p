---
id: classical_fpp.rational_enveloping_projection
title: Rational enveloping coaction and the relative PBW projection
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.compact_levi_grading
- classical_fpp.opposite_enveloping_comparison
- classical_fpp.parabolic_determinant_normalization
source:
  spans:
  - artifact: proof-classicalfpp-paraboliccartanprojection
    locator: line 54, ClassicalFPP.ProperThetaStableParabolic.leviCartanProjection_comp_centralProjection
lean:
  repository: fpp
  modules:
  - ClassicalFPP.EnvelopingCoaction
  - ClassicalFPP.ParabolicEnvelopingAction
  - ClassicalFPP.ParabolicCompactPBW
  - ClassicalFPP.EnvelopingActionCoaction
  - ClassicalFPP.ParabolicRationalCoefficients
  - ClassicalFPP.ParabolicCentralProjection
  - ClassicalFPP.ParabolicCartanProjection
  declarations:
  - ClassicalFPP.EnvelopingCoaction.comodule
  - ClassicalFPP.EnvelopingCoaction.natural
  - ClassicalFPP.EnvelopingCoaction.preservesBracket_of_injective
  - ClassicalFPP.ProperThetaStableParabolic.oppositeRadical_adjoint
  - ClassicalFPP.ProperThetaStableParabolic.envelopingProjection_rational
  - ClassicalFPP.EnvelopingCoaction.action_rational
  - ClassicalFPP.ProperThetaStableParabolic.envelopingCoefficient_rational
  - ClassicalFPP.ParabolicPBW.central_projection_congruence
  - ClassicalFPP.ParabolicPBW.central_projection_opposite_congruence
  - ClassicalFPP.ParabolicPBW.centralProjection
  - ClassicalFPP.ProperThetaStableParabolic.leviCartanProjection_comp_centralProjection
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational enveloping coaction and the relative PBW projection

**Statement.** A rational coaction on a Lie algebra that preserves its bracket extends to a multiplicative coaction on its universal enveloping algebra. This construction is natural for equivariant Lie homomorphisms. For the compact Levi action on the ambient Lie algebra and its parabolic subalgebras, the relative Poincaré–Birkhoff–Witt projection $\pi:U(\mathfrak g)\to U(\mathfrak l)$ is equivariant. If $(Z,\sigma)$ is a rational Levi module, then the coefficient map $u\otimes z\mapsto\sigma(\pi(u))z$ into $Z$ is equivariant, with $\sigma$ extended to $U(\mathfrak l)$.

The restriction of $\pi$ to the ambient center is an algebra homomorphism to the Levi center. For each central element $z$, the difference $z-\pi(z)$, with $\pi(z)$ included in $U(\mathfrak g)$, lies in the right ideal spanned by products $Xu$ with $X\in\mathfrak u$ and $u\in U(\mathfrak g)$. The same projection represents $z$ modulo the left ideal spanned by products $uX$ with $X$ in the opposite nilradical. Composing this relative projection with any Levi Cartan projection satisfying the positive-root congruence gives the ambient opposite Cartan projection.

**Proof plan.**

1. Compose the Lie coaction with the tensor extension of the canonical inclusion into the universal enveloping algebra. Bracket compatibility is exactly the identity needed to extend this map multiplicatively. The coassociativity and counit identities follow by checking Lie generators, as does naturality.
2. The opposite nilradical carries the negative grading coaction. For each of the parabolic, Levi, opposite parabolic and opposite nilradical, bracket compatibility follows by composing with its inclusion into the ambient Lie algebra. Tensoring the inclusion with the coordinate algebra preserves injectivity.
3. On a relative Poincaré–Birkhoff–Witt product, $\pi$ is the product of the enveloping Levi projection and the scalar augmentation of the opposite nilradical. The Levi projection is equivariant, and the augmentation has the trivial coaction because it kills Lie generators. Multiplicativity of the coaction and relative Poincaré–Birkhoff–Witt multiplication prove the equality on the ambient enveloping algebra.

4. Extend the Levi action to the enveloping algebra. Rational covariance on Lie generators gives covariance on the entire enveloping algebra by multiplicativity. Compose its evaluation with the tensor product of the equivariant projection and the identity on $Z$.

5. Use an ordered Poincaré–Birkhoff–Witt basis with the positive nilradical factors first and a basis of the opposite parabolic second. Centrality forces every coefficient of nonzero grading to vanish. Among monomials containing no positive nilradical factor, grading zero forces every factor to lie in the Levi. The remaining terms belong to the stated right ideal. The relative projection is the identity on the included Levi algebra and kills this ideal. Its compatibility with multiplication by Levi generators proves that the image of an ambient central element commutes with the Levi algebra. Right stability of the ideal then proves multiplicativity on the center. Applying the enveloping adjoint exchanges the two nilradical ideals and gives the opposite congruence.
6. The full positive root subalgebra contains the nilradical because the positive system is adapted. The one-sided congruence for the relative projection and the congruence for the Levi Cartan projection therefore give the one-sided congruence for their composite. Uniqueness of the ambient opposite Cartan projection identifies the composite. $\square$

**Scope.** The coefficient identity on the rational tensor product gives the [comparison on the balanced induced module](../01_adjunctions/rational_induction_comparison.md). The [determinant twist](../03_bottom_layer/rational_determinant_twist.md) gives the normalized Levi module used in the comparison. The derived unitarity theorem requires further results.
