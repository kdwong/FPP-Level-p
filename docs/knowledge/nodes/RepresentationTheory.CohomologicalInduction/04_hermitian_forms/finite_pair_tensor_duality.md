---
id: classical_fpp.finite_pair_tensor_duality
title: Tensor–Hom adjunction for finite-dimensional algebraic pair modules
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.pair_tensor_exactness
- classical_fpp.rational_point_separation
source:
  spans:
  - artifact: proof-classicalfpp-pairtensorhomfunctor
    locator: line 26, ClassicalFPP.Representations.tensorRightHomIso_hom_app
lean:
  repository: fpp
  modules:
  - ClassicalFPP.RationalFiniteDual
  - ClassicalFPP.PairFiniteDual
  - ClassicalFPP.PairTensorAdjunction
  - ClassicalFPP.PairTensorCoinvariantAdjunction
  - ClassicalFPP.PairFiniteDualRestriction
  - ClassicalFPP.CompactRestrictionTensorBidual
  - ClassicalFPP.PairTensorCoherence
  - ClassicalFPP.PairTensorDualFactors
  - ClassicalFPP.PairTensorDualRestrictionComparison
  - ClassicalFPP.PairTensorHomComplex
  - ClassicalFPP.PairTensorHomFunctor
  declarations:
  - ClassicalFPP.RationalComodule.finiteDual
  - ClassicalFPP.RationalComodule.tangentFunctional_comp_antipode
  - ClassicalFPP.RationalComodule.finiteDual_differential
  - ClassicalFPP.Representations.finiteDualModule
  - ClassicalFPP.Representations.finiteDualModuleMap
  - ClassicalFPP.Representations.tensorDualHomLinearEquiv
  - ClassicalFPP.Representations.tensorDualHomLinearEquiv_precomp_factor
  - ClassicalFPP.Representations.tensorDualAdjunction
  - ClassicalFPP.Representations.tensorRight_preservesProjectiveObjects
  - ClassicalFPP.Representations.restrictCompactFiniteDualIso
  - ClassicalFPP.Representations.restrictCompactTensorDualIso
  - ClassicalFPP.Representations.restrictCompactFiniteDualIso_bidual
  - ClassicalFPP.Representations.restrictCompactTrivialTensorDual
  - ClassicalFPP.Representations.restrictCompactTrivialTensorBidual
  - ClassicalFPP.Representations.tensorAssocIso
  - ClassicalFPP.Representations.tensorCommIso
  - ClassicalFPP.Representations.tensorRightAssocIso
  - ClassicalFPP.Representations.tensorDualCompIso
  - ClassicalFPP.Representations.tensorDualCompIso_transpose
  - ClassicalFPP.Representations.tensorDualFactorIso
  - ClassicalFPP.Representations.tensorDualCompIso_hom
  - ClassicalFPP.Representations.restrictCompactTensorDualFactor_square
  - ClassicalFPP.Representations.tensorHomCochainIso
  - ClassicalFPP.Representations.tensorRightHomIso
  - ClassicalFPP.Representations.tensorRightHomIso_hom_app
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Tensor–Hom adjunction for finite-dimensional algebraic pair modules

**Statement.** Let $(\mathfrak a,H)$ be an algebraic pair whose complex points separate the coordinate algebra of $H$. Let $T$ be a finite-dimensional pair module and write $T^\vee$ for its contragredient, with actions
```math
(h\varphi)(t)=\varphi(h^{-1}t),\qquad
(x\varphi)(t)=-\varphi(xt)
```
for $h\in H(\mathbb C)$, $x\in\mathfrak a$, $\varphi\in T^\vee$, and $t\in T$. If $a\colon T\to T^\prime$ is a morphism between finite-dimensional pair modules, its transpose $a^\vee\colon (T^\prime)^\vee\to T^\vee$ is a morphism of pair modules. Tensoring on the right with $T$ is left adjoint to tensoring on the right with $T^\vee$. In particular, it preserves projective objects in the category of modules for the pair.

Compact restriction commutes with finite-dimensional contragredients under the identity on their underlying dual vector spaces. Reassociation and interchange of tensor factors are isomorphisms of algebraic pair modules. The isomorphism between successive right adjoints and the right adjoint for a tensor product identifies successive tensor–Hom transpositions with transposition after reassociation.

**Proof plan.**

1. The antipode applied to the matrix coefficients defines an algebraic coaction on $T^\vee$. Evaluation at complex points gives the displayed contragredient group action, which verifies coassociativity by comparison with the cofree comodule. Differentiating the antipode at the identity negates the tangent functional and gives the displayed Lie algebra action.
2. The ordinary complex linear tensor–Hom correspondence is equivariant for the diagonal actions and the contragredient action. It is natural in both pair modules and hence gives the adjunction. For a morphism $a\colon T\to T^\prime$, precomposition by $1_X\otimes a$ corresponds under transposition to postcomposition by $1_Y\otimes a^\vee$.
3. Tensoring with $T^\vee$ preserves surjections. The adjunction therefore gives the lifting property for the tensor product of any projective module with $T$. $\square$

**Scope.** The statement applies to finite-dimensional $T$ and arbitrary modules in the other tensor and Hom arguments. [Januszewski, §1.4.4](https://arxiv.org/pdf/1604.04253)
