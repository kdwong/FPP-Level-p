---
id: classical_fpp.lie_induction_shapiro
title: Shapiro comparison for algebraic pair coinvariants
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.induced_pair_coinvariants
- classical_fpp.lie_restriction_induction
source:
  spans:
  - artifact: proof-classicalfpp-lieinductionshapiro
    locator: ClassicalFPP.RationalInduction.lieInductionDerivedCoinvariantIso
lean:
  repository: fpp
  modules:
  - ClassicalFPP.LieInductionShapiro
  declarations:
  - ClassicalFPP.RationalInduction.lieInductionFunctor_additive
  - ClassicalFPP.RationalInduction.lieInduction_preservesHomology
  - ClassicalFPP.RationalInduction.lieInduction_preservesProjectiveObjects
  - ClassicalFPP.RationalInduction.lieInductionDerivedCoinvariantIso_hom_app_resolution
  - ClassicalFPP.RationalInduction.lieInductionDerivedCoinvariantIso
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Shapiro comparison for algebraic pair coinvariants

**Theorem.** Let $(\mathfrak h,M)\subseteq(\mathfrak g,M)$ be compatible algebraic pairs with the same algebraic group $M$, and assume that both categories of algebraic pair modules have enough projective objects. For $\mathfrak a=\mathfrak h,\mathfrak g$, let $C_{\mathfrak a}$ denote simultaneous Lie algebra and rational $M$-coinvariants: the largest quotient on which the Lie action and the $M$-coaction are trivial. Define
```math
I(Z)=U(\mathfrak g)\otimes_{U(\mathfrak h)}Z
```
with its algebraic pair action. The functor $I$ is additive and exact and preserves projective objects. For every $n\in\mathbb N$ and every algebraic $(\mathfrak h,M)$-module $Z$, there is a natural isomorphism
```math
(L_n C_{\mathfrak h})(Z)\simeq (L_n C_{\mathfrak g})(I(Z)).
```
The isomorphism is computed on any projective resolution of $Z$ by applying the ordinary coinvariant comparison termwise.

**Proof.** Lie restriction is additive, so its left adjoint $I$ is additive. The relative Poincaré–Birkhoff–Witt theorem proves that $I$ preserves monomorphisms. As a left adjoint, $I$ preserves cokernels, and hence $I$ is exact. Restriction preserves epimorphisms, so its left adjoint $I$ preserves projective objects. Consequently, applying $I$ to a projective resolution of $Z$ gives a projective resolution of $I(Z)$. The natural isomorphism $C_{\mathfrak g}\circ I\simeq C_{\mathfrak h}$ identifies the resulting complexes of coinvariants. Taking homology gives the asserted isomorphism. Naturality and compatibility with the chosen resolution follow from the existing comparison of left derived functors. $\square$

**Scope.** This is the comparison of derived coinvariants required for the compact multiplicity calculation in [Theorem 2.3](../../../paper/02.md#L35). The comparison with the actual nilradical complex and rational determinant-line cancellation are verified in the compact multiplicity results. The comparison on the selected irreducible module is given in [Theorem 2.3](../../../paper/02.md#L35).
