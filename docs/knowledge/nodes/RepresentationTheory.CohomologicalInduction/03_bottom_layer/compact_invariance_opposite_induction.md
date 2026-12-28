---
id: classical_fpp.compact_invariance_opposite_induction
title: Compact invariance of the normalized opposite-induced form
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.determinant_hermitian_adjoint
- classical_fpp.rational_determinant_twist
- classical_fpp.rational_induction_comparison
- classical_fpp.opposite_deformation_nondegeneracy
- classical_fpp.rational_hermitian_dual
source:
  spans:
  - artifact: proof-classicalfpp-normalizedoppositealgebraichermitian
    locator: line 68, ClassicalFPP.ProperThetaStableParabolic.exists_injective_normalizedOppositeHermitianMap
lean:
  repository: fpp
  modules:
  - ClassicalFPP.AdjointTrace
  - ClassicalFPP.RationalPoints
  - ClassicalFPP.ParabolicCompactHermitian
  - ClassicalFPP.NormalizedOppositeAlgebraicHermitian
  declarations:
  - ClassicalFPP.conj_det_mul_det_eq_one
  - ClassicalFPP.RationalComodule.det_atPoint
  - ClassicalFPP.ProperThetaStableParabolic.determinantCharacter_unitary
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedOppositeInvariantHermitian
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedOppositeAlgebraicHermitian
  - ClassicalFPP.ProperThetaStableParabolic.exists_nondegenerate_normalizedOppositeAlgebraicHermitian
  - ClassicalFPP.ProperThetaStableParabolic.exists_injective_normalizedOppositeHermitianMap
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact invariance of the normalized opposite-induced form

**Statement.** Suppose that evaluation of the adjoint coaction at each real compact point commutes with conjugation on the complexified Lie algebra. Let $Z$ be an algebraic Levi module with an invariant Hermitian form. The normalized opposite-parabolic induced module carries a Hermitian form invariant under the real points of the compact Levi and adjoint-invariant under the enveloping algebra. Its restriction to the inducing space is the original form on $Z$. When the adjoint coaction is defined over the real form and the Levi form is invariant for the algebraic pair, the same conclusion holds for the pairing of every algebraic compact Levi point with its conjugate. For a weakly good inducing parameter and nondegenerate Levi form, the normalized opposite form is nondegenerate and induces an injective map into the rational Hermitian dual. Evaluation on the inducing vectors recovers the Levi form.

**Proof plan.**

1. Evaluation at an algebraic point gives linear operators on the comodules. The adjoint operator is a Lie algebra automorphism. At a real compact Levi point it preserves the sesquilinear Killing pairing on the nilradical, given by $(x,y)\mapsto\kappa(\bar x,y)$. This pairing separates vectors, so the determinant of the operator on the nilradical has modulus one.
2. The determinant character therefore preserves the original Hermitian form upon twisting. The embedding of the inducing space intertwines the compact Levi actions.
3. Pull back the enveloping-invariant form by the action of the compact Levi point. Covariance of the Lie action and commutation with conjugation give adjointness on Lie generators, hence on the enveloping algebra. The pullback agrees with the original form on the two inducing vectors. Uniqueness of the enveloping-invariant pairing gives equality.

4. For the algebraic assertion pull back the first argument by the conjugate point and the second by the original point. The compatibility of the real form with the adjoint coaction gives the required adjointness on Lie generators. The product of the determinant evaluated at the point and the conjugate of its evaluation at the conjugate point is one. Thus the pullback agrees on the inducing vectors and uniqueness applies.

5. At parameter zero the left radical is an enveloping submodule which has zero intersection with the inducing image. The weakly good intersection theorem implies that this radical is zero. Hermitian symmetry gives zero right radical, and evaluation of the resulting map into the rational Hermitian dual recovers the original form.

**Scope.** The adjoint compatibility with the real form is an explicit hypothesis on the Cartan pair. The result concerns the form before applying derived functors. [Knapp–Vogan, Proposition 0.43](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf)
