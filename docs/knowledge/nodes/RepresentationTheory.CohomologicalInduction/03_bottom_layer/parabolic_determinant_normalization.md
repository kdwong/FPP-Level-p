---
id: classical_fpp.parabolic_determinant_normalization
title: Determinant normalization on the parabolic and its Levi
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.weakly_good_def
source:
  spans:
  - artifact: proof-classicalfpp-parabolicdeterminanttwist
    locator: line 151, ClassicalFPP.ProperThetaStableParabolic.IsNormalizedInflation.exists_intertwines_leviDeterminantTwist
lean:
  repository: fpp
  modules:
  - ClassicalFPP.DeterminantDifferential
  - ClassicalFPP.ParabolicDeterminantTwist
  - ClassicalFPP.ParabolicDeterminantDifferential
  declarations:
  - ClassicalFPP.tangent_det_coefficientMatrix
  - ClassicalFPP.ProperThetaStableParabolic.trace_radicalAction_eq_zero
  - ClassicalFPP.ProperThetaStableParabolic.trace_radicalAction_eq_trace_levi
  - ClassicalFPP.ProperThetaStableParabolic.projection_rational
  - ClassicalFPP.ProperThetaStableParabolic.tangent_determinantCharacter
  - ClassicalFPP.ProperThetaStableParabolic.IsNormalizedInflation.exists_intertwines_leviDeterminantTwist
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Determinant normalization on the parabolic and its Levi

**Statement.** Let $\mathfrak q=\mathfrak l\oplus\mathfrak u$ be a proper $\theta$-stable parabolic in the prescribed algebraic pair. Let $p:\mathfrak q\to\mathfrak l$ denote the Levi projection and let $\tau(Y)=\operatorname{tr}(\operatorname{ad}(Y)|_{\mathfrak u})$. Then $\tau$ vanishes on $\mathfrak u$ and factors through $p$. The Levi projection is equivariant for the rational action of $L\cap K$, and the differential of the determinant character of the action on $\mathfrak u$ is the restriction of $\tau$ to the compact Levi Lie algebra. In particular the Lie action in the normalized inflation of a Levi module is the inflation of its determinant-twisted Levi action.

**Proof plan.**

1. On a root space of positive grade, bracket with the grading element acts by a nonzero scalar. Every vector in that root space is therefore a commutator of parabolic elements. The trace of the commutator of their actions on $\mathfrak u$ vanishes. Extend linearly over the positive root spaces.
2. The Levi and nilradical coactions are restrictions of the ambient adjoint coaction. Tensoring their inclusions with the coordinate algebra preserves injectivity over $\mathbb C$. The two restricted coactions thus give the coaction on the parabolic direct sum and prove equivariance of its projection.
3. For a tangent functional $D$ and counit $\epsilon$, evaluate the coefficient matrix of the rational action under $f\mapsto\epsilon(f)+tD(f)$ in $\mathbb C[t]/(t^2)$. The counit matrix is the identity. The coefficient of $t$ in $\det(1+tA)$ is $\operatorname{tr}(A)$, where $A$ is the matrix of the differentiated coaction. On the nilradical this differentiated action is the adjoint action of the compact Levi Lie algebra.

**Scope.** The results identify the Lie action of any supplied normalized inflation. Construction of the normalized inflation as a pair module and equivariance of the enveloping-algebra comparison are separate steps.
