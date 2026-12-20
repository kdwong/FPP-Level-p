---
id: classical_fpp.rational_induction_comparison
title: Balanced rational induction and the parabolic comparison
kind: lemma
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.rational_enveloping_projection
- classical_fpp.rational_pair_subquotients
- classical_fpp.algebraic_cohomology_def
- classical_fpp.compact_levi_grading
source:
  spans:
  - artifact: proof-classicalfpp-parabolicinductioncomparison
    locator: line 79, ClassicalFPP.ProperThetaStableParabolic.rationalComparison_injective_on_inducingSpace
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalTensorMaps
  - ClassicalFPP.RationalInduction
  - ClassicalFPP.ParabolicInflation
  - ClassicalFPP.ParabolicRationalInduction
  - ClassicalFPP.RationalTangent
  - ClassicalFPP.RationalInducedPair
  - ClassicalFPP.ParabolicInductionComparison
  declarations:
  - ClassicalFPP.RationalInduction.relationSubcomodule
  - ClassicalFPP.RationalInduction.generator_rational
  - ClassicalFPP.ProperThetaStableParabolic.oppositeLeviProjection_rational
  - ClassicalFPP.ProperThetaStableParabolic.comparisonCounit_rational
  - ClassicalFPP.ProperThetaStableParabolic.comparisonCounit_parabolic
  - ClassicalFPP.RationalInduction.pairModule
  - ClassicalFPP.ProperThetaStableParabolic.existsUnique_rationalComparison
  - ClassicalFPP.ProperThetaStableParabolic.rationalComparison_injective_on_inducingSpace
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Balanced rational induction and the parabolic comparison

**Statement.** Let $Z$ be an algebraic module for the Levi pair and let $\mathfrak q$ and $\overline{\mathfrak q}$ be the two parabolics. The balanced quotient
$$
I=U(\mathfrak g)\otimes_{U(\overline{\mathfrak q})}Z
$$
carries the rational compact Levi action, with its differentiated action agreeing with insertion of the compact Levi Lie algebra in $\mathfrak g$. The coefficient map $u\otimes z\mapsto \sigma(\pi(u))z$ descends from the free tensor product to $I$, intertwines the original parabolic action, and recovers $z$ on $1\otimes z$. Here $\pi$ is the relative Poincaré–Birkhoff–Witt projection and $\sigma$ is the enveloping action of the Levi on $Z$. For a supplied algebraic coinduced module with counit, this map determines a unique comparison of algebraic pair modules. Its restriction to the inducing space is injective. [Knapp–Vogan, Proposition 0.43](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf)

**Proof plan.**

1. The balancing submodule is the image of $a\otimes X\otimes z\mapsto a\iota(X)\otimes z-a\otimes\sigma(X)z$. All constituent maps are equivariant. In particular the unit is fixed in the enveloping algebra. The image and quotient therefore carry the rational coaction. The Levi projection of the opposite parabolic is equivariant by its decomposition into the Levi and the opposite nilradical.
2. The derivative of the rational enveloping adjoint action is the inner derivation $u\mapsto\iota(D)u-u\iota(D)$ for a compact Lie algebra element $D$. The product rule differentiates the tensor coaction. The balancing relations cancel $-u\iota(D)\otimes z$ with $u\otimes Dz$, leaving the ambient Lie action. Enveloping multiplication gives rational covariance of that action.
3. The relative projection's right covariance proves the coefficient's balancing relation. Its left covariance proves intertwining for the original parabolic. The equivariant quotient gives the compact covariance. Evaluation at the unit recovers the inducing vector, and the right adjunction determines the comparison.

**Scope.** The comparison is established for a supplied rational Levi module and a supplied coinduced realization. The [rational determinant twist](rational_determinant_twist.md) supplies the normalized Levi module. The [rational right adjoints](rational_right_adjoints.md) give a coinduced realization for the comparison. The derived comparison and positivity remain to be established.
