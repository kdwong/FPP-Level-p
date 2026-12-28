---
id: classical_fpp.completed_restriction
title: Algebraic completed restriction and its Hecke Hom correspondence
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.bernstein_tensor
- classical_fpp.balanced_tensor_adjunction
- classical_fpp.pair_hecke_reconstruction
- classical_fpp.pair_hecke_local_units
- classical_fpp.finite_pair_tensor_duality
source:
  spans:
  - artifact: proof-classicalfpp-ordinarycompletedtensor
    locator: line 59, ClassicalFPP.PairHecke.ordinaryRestrictionToCompleted_tensor
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompletedRestriction
  - ClassicalFPP.CompletedRestrictionReciprocity
  - ClassicalFPP.BernsteinAdjunction
  - ClassicalFPP.OrdinaryCompletedRestriction
  - ClassicalFPP.OrdinaryCompletedTensor
  declarations:
  - ClassicalFPP.PairHecke.completedHomAction
  - ClassicalFPP.PairHecke.completedRestrictionAction
  - ClassicalFPP.PairHecke.completedRestriction
  - ClassicalFPP.PairHecke.completedRestriction_pairAction
  - ClassicalFPP.PairHecke.bernsteinCompletedHeckeHomEquiv_apply
  - ClassicalFPP.PairHecke.bernsteinCompletedHeckeHomEquiv
  - ClassicalFPP.PairHecke.bernsteinCompletedHomEquiv
  - ClassicalFPP.PairHecke.completedRestrictionFunctor
  - ClassicalFPP.PairHecke.completedRestrictionFunctor_map_apply
  - ClassicalFPP.PairHecke.bernsteinCompletedAdjunction
  - ClassicalFPP.PairHecke.ordinaryRestrictionToCompleted
  - ClassicalFPP.PairHecke.ordinaryCompletedRestrictionIso
  - ClassicalFPP.PairHecke.ordinaryRestrictionToCompleted_naturality
  - ClassicalFPP.PairHecke.bernsteinHomEquivOfCommonUnit_comp_regular
  - ClassicalFPP.PairHecke.completedRestrictionTensorInverse_regular
  - ClassicalFPP.PairHecke.completedRestrictionTensorForward_regular
  - ClassicalFPP.PairHecke.ordinaryRestrictionToCompleted_tensor
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Algebraic completed restriction and its Hecke Hom correspondence

**Statement.** Let $(\mathfrak g,K)$ and $(\mathfrak g,H)$ be algebraic pairs with the same Lie algebra and the compact restriction data of Bernstein induction. Write $A$ and $B$ for their respective Hecke algebras. For a module $Y$ of the larger pair, its completed restriction to the smaller pair is the locally unital part of $\operatorname{Hom}_A(A,Y)$, with the $B$-action given by precomposition with the right action of $B$ on $A$. For every module $X$ of the smaller pair there is a bijection on Hecke intertwiners
$$
\operatorname{Hom}_A(A\otimes_B X,Y)
 \ \simeq\
\operatorname{Hom}_B\bigl(X,\operatorname{Hom}_A(A,Y)_{\mathrm{lu}}\bigr).
$$

Under the correspondence between Hecke intertwiners and algebraic pair homomorphisms, this bijection is natural in both arguments. Thus Bernstein induction is left adjoint to completed restriction on algebraic pair modules.

The regular embedding $y\mapsto[a\mapsto ay]$ gives a natural morphism from ordinary restriction to completed restriction. If one compact local identity fixes every vector of $Y$, this morphism is an isomorphism. The ordinary and completed Bernstein reciprocity correspondences agree through this morphism. Moreover, the tensor identity for completed restriction agrees through the regular embedding with the ordinary tensor identity for finite-dimensional contragredients.

**Proof plan.**

1. The right action of $B$ on $A$ commutes with left multiplication. It therefore induces the left $B$-action on $\operatorname{Hom}_A(A,Y)$. Compact local identities in $B$ give its locally unital submodule, which has the recovered action of the smaller algebraic pair. The Hecke action associated to the recovered pair module equals the original action on the locally unital submodule.
2. Apply the tensor–Hom bijection to the regular left $A$-module $A$. Because $X$ is locally unital, the resulting maps from $X$ have image in the locally unital submodule. On pure tensors the bijection takes $F$ to $x\mapsto[a\mapsto F(a\otimes x)]$.
3. An intertwiner for the recovered Hecke actions is a homomorphism of algebraic pair modules. The formula on pure tensors gives naturality in the inducing module. The Hom adjunction then equips completed restriction with its functorial action, given by postcomposition. $\square$

**Scope.** The adjunction applies to arbitrary target modules of the larger algebraic pair under the stated Hecke decompositions. The comparison with ordinary restriction under the rational contragredient is a further assertion. [Januszewski, §1.4.2](https://arxiv.org/pdf/1604.04253)
