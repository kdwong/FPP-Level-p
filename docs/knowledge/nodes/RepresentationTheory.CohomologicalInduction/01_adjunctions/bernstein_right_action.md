---
id: classical_fpp.bernstein_right_action
title: The right Hecke action under compact restriction
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.pair_hecke_algebra
- classical_fpp.pair_hecke_multipliers
- classical_fpp.compact_levi_grading
source:
  spans:
  - artifact: proof-classicalfpp-bernsteinrightaction
    locator: line 207, ClassicalFPP.PairHecke.restrictionRightAction
lean:
  repository: fpp
  modules:
  - SharedGK.HeckeAlgebras.PairRestrictionData
  - ClassicalFPP.PairHeckeRestriction
  - ClassicalFPP.BernsteinRightAction
  declarations:
  - ClassicalFPP.GKCoordinates.CompactRestriction.enveloping_adjoint
  - ClassicalFPP.ProperThetaStableParabolic.compactPairRestriction
  - ClassicalFPP.PairHecke.restrictionRightAction_tmul
  - ClassicalFPP.PairHecke.restrictionRightAction_rightTensorQuotient
  - ClassicalFPP.PairHecke.restrictionRightAction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The right Hecke action under compact restriction

**Statement.** Let $(\mathfrak g,K)$ and $(\mathfrak g,H)$ be algebraic pairs with the same ambient Lie algebra. Suppose the homomorphism $H\to K$ induces a coordinate bialgebra homomorphism $r$ and respects the adjoint coactions and the compact Lie algebra inclusions. Suppose the differentiated map is compatible with pullback of tangent functionals. The compact coordinate coalgebras are given as internal direct sums of finite-dimensional subcoalgebras, and their adjoint coactions preserve the Lie bracket. Then the algebra $\mathcal R(\mathfrak g,K)$ carries a right action of $\mathcal R(\mathfrak g,H)$, characterized on ordered pure tensors by
```math
x\cdot[u\otimes f]=(x\cdot u)\cdot r^*f,
\qquad r^*f=f\circ r.
```
Here the square brackets denote passage to the differential quotient, the right multiplication by $u$ is the right enveloping operator, and the right multiplication by $r^*f$ is right convolution. The compact Levi restriction of a theta-stable parabolic supplies the required compatibility of the pairs.

**Proof plan.**

1. Verify compatibility of the adjoint coactions on the generators of the universal enveloping algebra. Multiplicativity extends this compatibility to the entire enveloping algebra.
2. Compose right enveloping multiplication with right convolution by a pulled-back compact functional. The mixed identity for the adjoint coaction and compatibility of coordinate multiplication with pullback give the right multiplication law in the ordered algebra. Equivalently, this is a homomorphism to the opposite algebra of the endomorphism algebra.
3. The compact differential relation acts by zero by the compatibility of tangent functionals with pullback. The ordered right action therefore factors through the smaller Hecke quotient. $\square$

**Scope.** The right action is the one used for the balanced tensor product in Bernstein induction. [Januszewski, §1.4](https://arxiv.org/pdf/1604.04253)

**Lemma.** For $u\in U(\mathfrak g)$, $f\in\mathcal R(H)$, and $a\in\mathcal R(\mathfrak g,K)$, the right action of $(1\otimes f)\cdot u$ takes $a$ to $(a\cdot r^*f)\cdot u$.

**Proof.** In left order, $(1\otimes f)\cdot u$ is $\sum_i u_i\otimes a_i f$, where $\sum_i u_i\otimes a_i$ is the adjoint coaction of $u$ for $H$. Apply the right action to each summand. The mixed multiplication identity and compatibility of the adjoint coactions identify the resulting operator with right compact multiplication by $r^*f$ followed by right enveloping multiplication by $u$. $\square$
