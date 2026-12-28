---
id: classical_fpp.rational_right_adjoints
title: Rational parabolic and Zuckerman right adjoints
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.algebraic_cohomology_def
- classical_fpp.rational_pair_subquotients
- classical_fpp.rational_induction_comparison
- classical_fpp.rational_determinant_twist
- classical_fpp.zuckerman_complex
source:
  spans:
  - artifact: proof-classicalfpp-rationalcoinduction
    locator: line 102, ClassicalFPP.ProperThetaStableParabolic.normalizedCoinduced_isCoinduced
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CofreeLieAction
  - ClassicalFPP.EnvelopingAdjunction
  - ClassicalFPP.RationalPairCore
  - ClassicalFPP.RationalAdjunction
  - ClassicalFPP.RationalCoinduction
  - ClassicalFPP.RationalResolution
  - ClassicalFPP.HopfCoactionCancellation
  - ClassicalFPP.RationalAdjunctionEmbedding
  - ClassicalFPP.RationalCoinducedInfinitesimalCharacter
  declarations:
  - ClassicalFPP.RationalAdjunction.existsUnique_lift
  - ClassicalFPP.RationalCoinduction.isCoinduced
  - ClassicalFPP.RationalComodule.extendCoaction_antipode_coact
  - ClassicalFPP.RationalAdjunction.coefficientMap_injective
  - ClassicalFPP.RationalCoinduction.toEnveloping_injective
  - ClassicalFPP.Representations.isZuckerman_zuckermanModule
  - ClassicalFPP.ProperThetaStableParabolic.normalizedCoinduced_isCoinduced
  - ClassicalFPP.Representations.exists_derived_of_resolution
  - ClassicalFPP.ProperThetaStableParabolic.exists_isCohomologicallyInduced
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational parabolic and Zuckerman right adjoints

**Statement.** Restriction from the ambient Lie algebra to a parabolic at fixed compact group has an algebraic right adjoint on rational pair modules. Its evaluation map into full enveloping coinduction is injective and intertwines the ambient Lie actions. Restriction of the compact group at fixed Lie algebra also has an algebraic right adjoint, the Zuckerman functor. For the determinant-twisted Levi datum the parabolic comparison has these actual modules as its source and target. The termwise Zuckerman construction on an injective resolution of the normalized coinduced module realizes normalized cohomological induction. [Knapp–Vogan, §5 and Proposition 0.43](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf)

**Proof plan.**

1. At the level of Lie modules, parabolic coinduction is the enveloping-linear Hom space, with ambient action by right multiplication on the argument. Evaluation at the unit is its counit. For restriction of the compact group at fixed Lie algebra the underlying Lie module and evaluation map are the given module and its identity.
2. If the underlying right-adjoint Lie module is $H$ and the ambient compact coordinate algebra is $A$, equip $H\otimes_{\mathbb C} A$ with the coproduct on the second factor. Extend the Lie action using the adjoint coaction on the enveloping algebra. Take the largest Lie-stable subcomodule on which the compact differential agrees and evaluation intertwines the compact coactions.
3. First lift a restriction morphism by the underlying Lie adjunction. Then lift that map by the counit adjunction of the cofree comodule. Its image satisfies both identities and therefore lies in the specified submodule. Both counits determine the lift uniquely.

4. If a rational coinduced vector evaluates to zero, all its enveloping translates evaluate to zero. The defining coaction identity then implies that their inducing evaluations vanish as coefficient tensors. The Hopf antipode identity untwists the extended coaction. Consequently every ordinary enveloping evaluation annihilates the coefficient tensor. The full enveloping Hom space has separating evaluations, so the tensor is zero. $\square$

**Scope.** The two right adjoints and the normalized comparison are established for algebraic pair modules in the indicated universes. The construction from an injective resolution asserts existence of the cohomology module for that resolution.
