---
id: classical_fpp.rational_restricted_dual
title: The restricted dual of a rational comodule
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.rational_point_separation
- classical_fpp.rational_right_adjoints
source:
  spans:
  - artifact: proof-classicalfpp-pairrestricteddualfunctor
    locator: line 68, ClassicalFPP.Representations.restrictedDualFunctor
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalRestrictedDual
  - ClassicalFPP.RestrictedDualCoefficients
  - ClassicalFPP.PairRestrictedDual
  - ClassicalFPP.PairRestrictedDualFunctor
  declarations:
  - ClassicalFPP.RationalComodule.restrictedDualSubcomodule
  - ClassicalFPP.RationalComodule.restrictedDualEvaluation_injective
  - ClassicalFPP.RationalComodule.restrictedDual_atPoint
  - ClassicalFPP.RationalComodule.restrictedDualLift
  - ClassicalFPP.RationalComodule.restrictedDualLift_evaluation
  - ClassicalFPP.RationalComodule.restrictedDualTranspose
  - ClassicalFPP.RationalComodule.restrictedDualTranspose_evaluation
  - ClassicalFPP.RationalComodule.restrictedDualFiniteEquiv
  - ClassicalFPP.RationalComodule.restrictedDual_component
  - ClassicalFPP.RationalComodule.restrictedDual_differential
  - ClassicalFPP.Representations.restrictedDualModule
  - ClassicalFPP.Representations.restrictedDualModule_action_apply
  - ClassicalFPP.Representations.restrictedDualPairMap_evaluation
  - ClassicalFPP.Representations.restrictedDualFunctor
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The restricted dual of a rational comodule

**Statement.** Let $B$ be a commutative complex Hopf algebra separated by its complex points, and let $V$ be a rational $B$-comodule. Define $V^\vee$ as the subspace of the cofree comodule $V^*\otimes B$ given by the equations
```math
z(p)(v)=z(1)(p^{-1}v)
```
for every algebraic point $p$ and $v\in V$, where $V^*$ is the full algebraic dual and $z(p)$ evaluates the second tensor factor at $p$. This is a subcomodule, and evaluation at the identity embeds it in $V^*$. Any map from a rational comodule to $V^*$ that intertwines the contragredient point action factors uniquely through this embedding by a comodule homomorphism. Precomposition gives the transpose of each comodule homomorphism. The evaluation map is a linear isomorphism in finite dimension. The differentiated action on the embedded subspace is the negative transpose of the differentiated action on $V$. If $V$ is a module for an algebraic pair, $V^\vee$ carries the compatible pair action given by the negative transpose of the Lie algebra action. Together with precomposition this defines a contravariant functor on algebraic pair modules.

**Proof plan.**

1. The cofree point action is right translation on coefficients. The equations are preserved by translation since $(qp)^{-1}=p^{-1}q^{-1}$. Separation implies stability under the rational coaction and shows that the evaluation at the identity is injective.
2. Cofree lifting constructs the factorization and recovers the prescribed map at the identity. It therefore lifts precomposition to the restricted duals. In finite dimension the finite comodule dual supplies the full dual as a source for the same factorization. The contragredient point identities then extend to all linear functionals on the coordinate algebra by separation. The tangent functional changes sign under the antipode, which gives the negative transpose formula.
3. Extend the dual Lie action to the cofree comodule. Covariance under the evaluated actions makes it preserve the orbit equations. Compatibility with differentiation then gives the algebraic pair module on the invariant subcomodule. Transposing an equivariant map commutes with the differentiated actions. The identities for composition and identity maps follow by evaluating on vectors and using injectivity of evaluation. $\square$

**Scope.** This is the ordinary contragredient. The Hermitian dual additionally uses the conjugation supplied by the real form. [Knapp–Vogan, Theorem 0.44(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf)
