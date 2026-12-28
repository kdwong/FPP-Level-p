---
id: classical_fpp.rational_determinant_twist
title: Rational determinant twist and normalized inflation
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.parabolic_determinant_normalization
- classical_fpp.rational_induction_comparison
source:
  spans:
  - artifact: proof-classicalfpp-parabolicrationalnormalization
    locator: line 122, ClassicalFPP.ProperThetaStableParabolic.normalizedParabolic_isNormalizedInflation
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalTrace
  - ClassicalFPP.RationalTwist
  - ClassicalFPP.PairCharacterTwist
  - ClassicalFPP.ParabolicRationalNormalization
  declarations:
  - ClassicalFPP.RationalComodule.trace_rational
  - ClassicalFPP.RationalComodule.differential_twist
  - ClassicalFPP.Representations.twistCharacter
  - ClassicalFPP.ProperThetaStableParabolic.determinantTrace_rational
  - ClassicalFPP.ProperThetaStableParabolic.normalizedLevi
  - ClassicalFPP.ProperThetaStableParabolic.normalizedParabolic_isNormalizedInflation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational determinant twist and normalized inflation

**Statement.** Let $Z$ be an algebraic module for the Levi pair of a $\theta$-stable parabolic $\mathfrak q=\mathfrak l\oplus\mathfrak u$. The twist of $Z$ by $\det(\mathfrak u)$ carries a rational action of the compact Levi. Its action of $X\in\mathfrak l$ is the original action plus $\operatorname{tr}(\operatorname{ad}(X)|_{\mathfrak u})$ times the identity. Inflation along the Levi projection of $\mathfrak q$ realizes the normalized inducing module. Inflation along the opposite Levi projection gives the inducing module for opposite parabolic induction. [Knapp–Vogan, §5 and Proposition 0.43](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf)

**Proof plan.**

1. Equivariance of the bracket implies that the parabolic action on its nilradical is rationally covariant. In a basis of the nilradical, covariance expresses conjugation by the matrix of its rational action. The antipode gives the inverse of that matrix. The trace is invariant under this conjugation.
2. Multiply the coefficients of the coaction on $Z$ by the group-like coefficient of $\det(\mathfrak u)$. The character identities give coassociativity and the counit identity. The first-order product rule adds the trace to the differential. Invariance of the trace gives rational covariance of the twisted action.
3. The Levi projections are equivariant and compatible with the inclusion of the compact Lie algebra. The trace of the nilradical action vanishes on the nilradical, so inflation of the Levi twist has the prescribed parabolic action.

**Scope.** The normalized module and its opposite induction are constructed for every algebraic Levi pair module. The derived comparison and positivity require further results.
