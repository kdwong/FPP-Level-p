---
id: classical_fpp.rational_hermitian_counit
title: Rational Hermitian duality for opposite induction
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.rational_hermitian_dual
- classical_fpp.opposite_enveloping_hermitian
- classical_fpp.rational_right_adjoints
source:
  spans:
  - artifact: proof-classicalfpp-rationaloppositehermitianadjunction
    locator: line 191, ClassicalFPP.ProperThetaStableParabolic.rationalHermitianDual_oppositeInduced_nonempty_iso
lean:
  repository: fpp
  modules:
  - ClassicalFPP.ParabolicRationalHermitianDual
  - ClassicalFPP.FullOppositeHermitianAdjunction
  - ClassicalFPP.RationalOppositeHermitianAdjunction
  declarations:
  - ClassicalFPP.ProperThetaStableParabolic.rationalHermitianCounit
  - ClassicalFPP.ProperThetaStableParabolic.rationalHermitianCounit_evaluation
  - ClassicalFPP.ProperThetaStableParabolic.rationalHermitianCounit_intertwines
  - ClassicalFPP.ProperThetaStableParabolic.existsUnique_rationalHermitianComparison
  - ClassicalFPP.ProperThetaStableParabolic.fullOppositeHermitianLift_atPoint
  - ClassicalFPP.ProperThetaStableParabolic.rationalHermitianCounit_isUniversal
  - ClassicalFPP.ProperThetaStableParabolic.rationalHermitianDual_isCoinduced
  - ClassicalFPP.ProperThetaStableParabolic.rationalHermitianDual_oppositeInduced_nonempty_iso
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational Hermitian duality for opposite induction

**Statement.** Let $Z$ be a module for the Levi Lie algebra and its compact Levi group, and let $I$ be its algebraic induction from the opposite parabolic, with $j\colon Z\to I$ the inducing map. Suppose the Cartan adjoint coaction is defined over the real form and the complex points of the compact Levi separate its coordinate algebra. Restriction along $j$ maps $I^h$ into $Z^h$, where the superscript $h$ denotes the rational Hermitian dual. The restriction intertwines the parabolic Lie algebra actions when $Z^h$ is inflated along the Levi projection. Restriction is the counit of the algebraic coinduction universal property. Thus $I^h$ is isomorphic as an algebraic pair module to the parabolic coinduced module of the inflated $Z^h$.

**Proof plan.**

1. The inducing map is rational. Precomposition with the inducing map intertwines the point actions on Hermitian functionals, so the rational-dual lifting property gives the restriction homomorphism on rational comodules.
2. Conjugation exchanges the two parabolics and commutes with the Levi projections. The defining relations on the inducing vectors and the negative transpose formula then show Lie equivariance.
3. The full Hermitian dual has the enveloping-algebra lifting property. Conjugate the lift by a complex point on its source and the conjugate point on the inducing module. This preserves infinitesimal equivariance and the values on inducing vectors. Uniqueness of the enveloping lift gives equivariance under all complex points.
4. The lifting property of the rational Hermitian dual gives the lift on rational comodules. Injectivity of evaluation and uniqueness of the enveloping lift prove the rational adjunction, and uniqueness of coinduced realizations gives the isomorphism. $\square$

**Scope.** The isomorphism is proved for the rational algebraic pair modules before taking any derived functors. [Knapp–Vogan, Proposition 0.43(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=25)

