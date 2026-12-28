---
id: classical_fpp.balanced_tensor_adjunction
title: Tensor–Hom adjunction for algebras with local identities
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
uses:
- classical_fpp.balanced_tensor
- classical_fpp.pair_hecke_local_units
source:
  spans:
  - artifact: proof-classicalfpp-balancedtensoradjunction
    locator: line 141, ClassicalFPP.BalancedTensor.localHomEquiv
lean:
  repository: fpp
  modules:
  - ClassicalFPP.BalancedTensorAdjunction
  declarations:
  - ClassicalFPP.BalancedTensor.homAction
  - ClassicalFPP.BalancedTensor.tensorHomEquiv
  - ClassicalFPP.BalancedTensor.localAction
  - ClassicalFPP.BalancedTensor.localAction_localUnit
  - ClassicalFPP.BalancedTensor.localHomEquiv
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Tensor–Hom adjunction for algebras with local identities

**Statement.** Let $A$ and $B$ be complex algebras that may lack units, let $M$ have commuting left $A$- and right $B$-actions, and let $X$ and $Y$ be left modules over $B$ and $A$, respectively. The action $(b\phi)(m)=\phi(mb)$ makes $\operatorname{Hom}_A(M,Y)$ a left $B$-module. There is a linear bijection
$$
\operatorname{Hom}_A(M\otimes_BX,Y)\ \simeq\
\operatorname{Hom}_B(X,\operatorname{Hom}_A(M,Y)).
$$
If $B$ has a directed family of left local identities $e_t$, let $Z_{\mathrm{lu}}\subset Z$ denote the vectors of a left $B$-module $Z$ fixed by all sufficiently large $e_t$. Then $Z_{\mathrm{lu}}$ is a $B$-submodule. If $X=X_{\mathrm{lu}}$, the right side of the bijection is unchanged by replacing the target by $\operatorname{Hom}_A(M,Y)_{\mathrm{lu}}$.

**Proof plan.**

1. Send a map $F$ on the balanced tensor product to the map $x\mapsto[m\mapsto F(m\otimes x)]$. Commutation with the left $A$-action is the assertion that each inner map is $A$-linear. The balancing relation is exactly the equivariance of the outer map for the $B$-action. The inverse is evaluation on pure tensors, which extends by the universal property of the balanced tensor product.
2. If $e_t b=b$, then $e_t(bz)=bz$. Thus the subspace of vectors fixed by all sufficiently large local identities is preserved by the $B$-action. Every $B$-linear map from $X$ into $Z$ sends each vector fixed by certain local identities to a vector fixed by the same identities. Restriction to $Z_{\mathrm{lu}}$ is therefore a linear bijection on these equivariant maps. $\square$

**Scope.** Taking the regular module of a pair Hecke algebra as $M$ gives the algebraic Hom construction used for completed restriction. [Januszewski, §1.4.2](https://arxiv.org/pdf/1604.04253)
