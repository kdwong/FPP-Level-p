---
id: classical_fpp.bernstein_adjoint_projection
title: Evaluation of the adjoint action under left derived induction
kind: lemma
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.completed_restriction
- classical_fpp.finite_pair_tensor_duality
- classical_fpp.lie_restriction_induction
- classical_fpp.left_cohomological_induction
- classical_fpp.zuckerman_tensor_projection
- classical_fpp.compact_regular_tensor
source:
  spans:
  - artifact: proof-classicalfpp-pairtensormatrixcoefficient
    locator: line 24, ClassicalFPP.Representations.matrixCoefficient_tensorBasis
lean:
  repository: fpp
  modules:
  - ClassicalFPP.AdjunctionProjection
  - ClassicalFPP.LeftDerivedProjection
  - ClassicalFPP.LeftDerivedCoherence
  - ClassicalFPP.BernsteinAdjointAction
  - ClassicalFPP.CompletedRestrictionAdjoint
  - ClassicalFPP.BernsteinTensorProjection
  - ClassicalFPP.BernsteinTensorReciprocity
  - ClassicalFPP.BernsteinOrdinaryTensorReciprocity
  - ClassicalFPP.BernsteinTensorGenerator
  - ClassicalFPP.BernsteinTensorComposition
  - ClassicalFPP.BernsteinLieRestrictionTensor
  - ClassicalFPP.BernsteinTensorNaturality
  - ClassicalFPP.BernsteinTensorCurried
  - ClassicalFPP.BernsteinContragredientComposition
  - ClassicalFPP.BernsteinCurriedAdjointAction
  - ClassicalFPP.PairTensorMatrixCoefficient
  declarations:
  - ClassicalFPP.leftAdjointProjection_evaluation
  - ClassicalFPP.LeftDerived.projectionIsoObj_app_compatibility
  - ClassicalFPP.LeftDerived.mapProjectiveResolution_augmentation_zero
  - ClassicalFPP.LeftDerived.projectionIso_hom_app_eq
  - ClassicalFPP.LeftDerived.projectionIsoObj_square
  - ClassicalFPP.LeftDerived.projectionIsoObj_comp_naturality
  - ClassicalFPP.LeftDerived.projectionIsoObj_natural_comparison
  - ClassicalFPP.LeftDerived.projectionIsoObj_coevaluation_compatibility
  - ClassicalFPP.PairHecke.bernsteinAdjointTensorIso
  - ClassicalFPP.PairHecke.bernsteinDerived_adjointAction_of_completion
  - ClassicalFPP.PairHecke.completedRestriction_adjointEvaluation
  - ClassicalFPP.PairHecke.completedRestriction_adjointAction
  - ClassicalFPP.PairHecke.bernsteinAdjointProjectionIso
  - ClassicalFPP.PairHecke.bernsteinDerived_adjointAction
  - ClassicalFPP.PairHecke.bernsteinTensorProjectionIso
  - ClassicalFPP.PairHecke.bernsteinDerivedTensorIsoObj
  - ClassicalFPP.PairHecke.bernsteinTensorProjection_reciprocity
  - ClassicalFPP.PairHecke.bernsteinHomEquivOfCommonUnit_tensor
  - ClassicalFPP.PairHecke.bernsteinTensorProjection_compactGenerator
  - ClassicalFPP.PairHecke.bernsteinTensorProjection_comp
  - ClassicalFPP.PairHecke.bernsteinDerivedTensorProjection_comp
  - ClassicalFPP.PairHecke.bernsteinLieRestrictionTensor_square
  - ClassicalFPP.PairHecke.bernsteinDerivedLieRestrictionTensor_square
  - ClassicalFPP.PairHecke.bernsteinTensorProjection_factorIso
  - ClassicalFPP.PairHecke.bernsteinDerivedTensorProjection_factorIso
  - ClassicalFPP.PairHecke.bernsteinTensorContragredientProjection
  - ClassicalFPP.PairHecke.bernsteinDerivedContragredientProjectionObj_hom
  - ClassicalFPP.PairHecke.bernsteinDerivedTensorProjection_transpose
  - ClassicalFPP.PairHecke.bernsteinDerivedContragredientProjection_comp
  - ClassicalFPP.PairHecke.bernsteinDerivedLieRestrictionContragredient_square
  - ClassicalFPP.PairHecke.bernsteinDerived_adjointAction_curried
  - ClassicalFPP.Representations.matrixCoefficient_tensorBasis
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Evaluation of the adjoint action under left derived induction

**Statement.** Let $\mathcal C$ and $\mathcal D$ be abelian categories with enough projectives in $\mathcal C$. Let $L:\mathcal C\to\mathcal D$ be additive and let $S$ and $T$ be exact endofunctors of $\mathcal C$ and $\mathcal D$, respectively. Suppose $S$ preserves projectives and let $\eta_X:T(LX)\xrightarrow{\sim}L(SX)$ be natural in $X$. Given natural transformations $\nu:S\to\mathrm{id}_{\mathcal C}$ and $\mu:T\to\mathrm{id}_{\mathcal D}$, assume that $L(\nu_X)\circ\eta_X=\mu_{LX}$ for every $X$. Then, for every $n\ge 0$, the induced isomorphism $\eta_{n,X}:T(L_n X)\xrightarrow{\sim}L_n(SX)$ satisfies
```math
L_n(\nu_X)\circ\eta_{n,X}=\mu_{L_n X}.
```

If $L$ has right adjoint $R$, and $T$ and $S$ have right adjoints $T^\vee$ and $S^\vee$, respectively, an isomorphism $R T^\vee\simeq S^\vee R$ induces the projection isomorphism $\eta$. For this $\eta$ the ordinary evaluation identity follows when the right-adjoint isomorphism carries the transpose of $\mu$ under $R$ to the transpose of $\nu$. Here transposition means passage through the respective tensor–Hom adjunctions.

**Proof.** For the assertion about adjoints, transpose both sides of the ordinary identity through the composite adjunction. The images agree by naturality of the unit of $L\dashv R$ and the assumed identity of the transposed evaluations. For the derived assertion, take a projective resolution $P_\bullet\to X$. The complex $S(P_\bullet)$ is a projective resolution of $SX$, and the termwise map $\nu_{P_\bullet}$ lifts $\nu_X$. In each degree, the composite of the ordinary projection with the image of that lift is $\mu_{L(P_\bullet)}$. Passing to homology gives the asserted identity, since the exact functor $T$ commutes with homology. $\square$

For any finite-dimensional ambient pair module, completed restriction gives the tensor projection for Bernstein induction and every left derived degree. The projection commutes with Bernstein reciprocity and tensor–Hom transposition. When a target module and its tensor with the finite contragredient each admit a common compact local identity, the same transposition identity holds for ordinary Bernstein reciprocity. The comparison of ordinary and completed restriction proves this last assertion by cancellation through the regular embedding.

A commutative square of ordinary projections with exact comparison functors induces a commutative square on the corresponding left derived objects when the coefficient functors preserve projectives. The two composites are computed on the same initial projective resolution. The natural transformation between the two composites on coefficients gives a morphism between the iterated images of that resolution, and the commuting square follows by taking homology.

The ordinary Bernstein tensor projection on compact Hecke generators also has an explicit formula. Let $a$ belong to the coordinate algebra of the compact group. Write $[a,x]$ for the tensor of the Hecke functional associated to the density $a$ and the coefficient $x$. If $b_j$ is a basis of $T$ and $b_j^*$ is the dual basis, write $c_j(t)$ for the matrix coefficient of $b_j^*$ and $t$. The tensor projection sends $[a,x]\otimes t$ to $\sum_j [a c_j(t),x\otimes b_j]$. The formula follows by evaluating completed Bernstein reciprocity on compact densities. Matrix coefficients multiply under tensor products. Consequently, the two successive projections agree with the tensor product projection under the associativity isomorphisms. The formula also gives compatibility with restriction of the Lie algebra action and with isomorphisms of finite tensor factors. These equalities hold in each left derived degree.

If the ordinary projection preserves a natural tensor evaluation, the contragredient projection preserves its transpose. Indeed, expand the transpose in dual bases and apply the generator formula for the tensor factor and its contragredient. Their matrices of coefficients are inverse over the coordinate algebra, so the sums reduce to the inducing transpose. Applying the projective resolution comparison gives this identity in each left derived degree.

**Application.** For Bernstein induction, $R$ is completed restriction. Take $S$ and $T$ to be tensor product with the restricted and ambient adjoint representations. The tensor identity for completed restriction and its compatibility with the transposed evaluations are proved in Lean. Substituting these proofs into the derived projection theorem gives the Bernstein action formula without an additional completion hypothesis. The Bernstein and Zuckerman action formulas together give the ambient middle-degree isomorphism. [Middle-degree comparison](bernstein_zuckerman_compact_multiplicity.md) [Januszewski, §2.2](https://arxiv.org/pdf/1604.04253#page=22)
